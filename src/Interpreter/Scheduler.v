From CoreErlang.Interpreter Require Import StepFunctions InterpreterAux.
From CoreErlang.Concurrent  Require Import NodeSemantics.

(** This file contains some functions needed by the interpreter.
    Some of the things in here were moved to the Haskell side,
    and they should be removed in the future.
    
    "nodeSimpleStep" performs a step with the "interProcessStepFunc",
    where either a PID or a pair of PIDs is given. If a single PID is given,
    the following will happen:
     * If the process indicated by the PID is living, a non-arrival action
       will be attempted. This action is deterministic for all living processes
       (proof in "livingNonArrivalDet" in "Concurrent/NodeSemanticsLemmas.v").
       The action is given by "nonArrivalAction".
     * If the process indicated by the PID is dead, one of its links will be informed.
       The link chosen is the first of the linked process set converted into a list.
       Note that in the Interpreter, if a process dies, all of its links will get
       informed immediately by running the function repeatedly. This makes the order
       given by transforming the set into a list irrelevant.
    If a pair of PIDs are given, an arrival action will be attempted between the 2
    processes indicated by the PIDs, the first being the source and the second being
    the destination.
    
    "nodeFullyQualifiedStep" works essentially the same as "nodeSimpleStep", except for
    dead processes. For them, the linked process to be informed needs to be specified.
    This is not important to the interpreter, as all links get informed right after one
    another, which makes the order irrelevant.
*)

(** * Actions *)

(** The only non-arrival action that the live process `selfPID` can take (if
    it can take any, otherwise `τ`). `freshPID` is used as the PID of spawned
    processes. *)
Definition nonArrivalAction : LiveProcess -> PID -> PID -> Action :=
  fun '(fs, e, mb, links, flag) selfPID freshPID => 
    match fs with
      | [] => 
        match e with
          | RValSeq [_] => ε
          | RExc _ => ε
          | _ => τ
        end
      | FParams ident lval [] :: _ => 
        match ident with
          | ICall (VLit (Atom str_erlang)) (VLit (Atom fn)) => 
            if String.eqb str_erlang "erlang"
            then
              if String.eqb fn "!"
              then
                match lval with
                  | [VPid destPID] => 
                    match e with
                      | RValSeq [v] => ASend selfPID destPID (SMessage v)
                      | _ => τ
                    end
                  | _ => τ
                end
              else if String.eqb fn "exit"
              then
                match lval with
                  | [VPid destPID] =>
                    match e with
                      | RValSeq [v] => ASend selfPID destPID (SExit v false)
                      | _ => τ
                    end
                  | _ => τ
                end
              else if String.eqb fn "link"
              then
                match lval with
                  | [] => 
                    match e with
                      | RValSeq [VPid destPID] => ASend selfPID destPID SLink
                      | _ => τ
                    end
                  | _ => τ
                end
              else if String.eqb fn "unlink"
              then
                match lval with
                  | [] => 
                    match e with
                      | RValSeq [VPid destPID] => ASend selfPID destPID SUnlink
                      | _ => τ
                    end
                  | _ => τ
                end
              else if String.eqb fn "self"
              then
                match lval with
                  | [] =>
                    match e with
                      | RBox => ASelf selfPID
                      | _ => τ
                    end
                  | _ => τ
                end
              else if String.eqb fn "spawn"
              then
                match lval with
                  | [VClos ext id vars e'] =>
                    match e with
                      | RValSeq [l] => ASpawn freshPID (VClos ext id vars e') l false
                      | _ => τ
                    end
                  | _ => τ
                end
              else if String.eqb fn "spawn_link"
              then
                match lval with
                  | [VClos ext id vars e'] =>
                    match e with
                      | RValSeq [l] => ASpawn freshPID (VClos ext id vars e') l true
                      | _ => τ
                    end
                  | _ => τ
                end
              else if String.eqb fn "process_flag"
              then
                match lval with
                  | [VLit (Atom str_trap_exit)] =>
                    if String.eqb str_trap_exit "trap_exit"
                    then
                      match e with
                        | RValSeq [v] =>
                          match bool_from_lit v with
                            | Some _ => ε
                            | None => τ
                          end
                        | _ => τ
                      end
                    else τ
                  | _ => τ
                end
              else τ
            else τ
          | IPrimOp str_recv_peek_message =>
            if String.eqb str_recv_peek_message "recv_peek_message"
            then
              match e with
                | RBox =>
                  match peekMessage mb with
                    | Some _ => τ
                    | _ => ε
                  end
                | _ => τ
              end
            else τ
          | _ => τ
        end
      | _ => τ
    end.

(** The possible arrivals to the process `destPID`: the first signal from
    each source. *)
Definition arrivalActions : (* LiveProcess -> *) PID -> Ether -> list Action :=
  fun destPID eth =>
    let msgs := ether_domain_toList eth
    in (fix f l :=
      match l with
        | [] => []
        | (src, dst) :: l' =>
          if dst =? destPID
          then match ether_lookup (src, dst) eth with
                 | None => f l' (* shouldn't be possible, since (src, dst) is in the domain *)
                 | Some signals =>
                     match signals with
                     | [] => []
                     | s :: _ => [AArrive src dst s]
                     end ++ f l'
               end
          else f l'
      end) msgs.

(** The possible actions of the dead process `selfPID`: notifying one of
    its links. *)
Definition deadActions : DeadProcess -> PID -> list Action :=
  fun p selfPID =>
    let links := pids_toList (dead_domain p)
    in (fix f l :=
      match l with
        | [] => []
        | linkPID :: l' => match dead_lookup linkPID p with
                             | None => f l' (* shouldn't be possible, since linkPID is in the dom *)
                             | Some reason => ASend selfPID linkPID (SExit reason true) :: f l'
                           end
      end
    ) links.

(** The possible actions of the process `selfPID`. *)
Definition possibleActions : Process -> Ether -> PID -> PID -> list Action :=
  fun p eth selfPID freshPID =>
    match p with
      | inl p' => nonArrivalAction p' selfPID freshPID :: arrivalActions selfPID eth
      | inr p' => deadActions p' selfPID
    end.

(** * Round-robin configurations (used by the OCaml interpreter) *)

(** Non-empty lists. *)
Inductive ne_list (A : Type) : Type :=
| ne_single : A → ne_list A
| ne_cons : A → ne_list A → ne_list A.

Arguments ne_single {A} _.
Arguments ne_cons {A} _ _.

(** The `n`th element of a non-empty list. *)
Fixpoint nth_error_ne {A : Type} (l : ne_list A) (n : nat) : option A :=
  match n with
  | 0 => match l with
         | ne_single x => Some x
         | ne_cons x _ => Some x
         end
  | S n' => match l with
            | ne_single _ => None
            | ne_cons _ l' => nth_error_ne l' n'
            end
  end.

(** The length of a non-empty list. *)
Fixpoint length_ne {A : Type} (l : ne_list A) : nat :=
  match l with
  | ne_single _ => 1
  | ne_cons _ l' => S (length_ne l')
  end.

(** Deletes the `n`th element of a non-empty list (`None`, if the result
    would be empty, or `n` is out of range). *)
Fixpoint delete_nth_ne {A : Type} (l : ne_list A) (n : nat) : option (ne_list A) :=
  match n with
  | 0 => match l with
         | ne_single _ => None
         | ne_cons _ l' => Some l'
         end
  | S n' => match l with
            | ne_single _ => None
            | ne_cons x l' => 
                match l' with
                | ne_single _ =>
                    match n' with
                    | 0 => Some (ne_single x)
                    | _ => None
                    end
                | ne_cons _ _ =>
                    match delete_nth_ne l' n' with
                    | Some l'' => Some (ne_cons x l'')
                    | None => None
                    end
                end
            end
  end.

(** Round-robin configurations: the scheduled PIDs, and the index of the
    current one. *)
Inductive RRConfig : Type :=
  | RREmpty : RRConfig
  | RRConf : ne_list PID -> nat -> RRConfig.

(** The current PID. *)
Definition currPID (conf : RRConfig) : option PID :=
  match conf with
  | RRConf l n => nth_error_ne l n
  | RREmpty => None
  end.

(** Steps to the next PID (cyclically). *)
Definition nextConf (conf : RRConfig) : RRConfig :=
  match conf with
  | RREmpty => RREmpty
  | RRConf l n =>
      if S n <? length_ne l
      then RRConf l (S n)
      else RRConf l 0
  end.

(** Inserts a PID at the beginning, without changing the current PID. *)
Definition insertToConf (conf : RRConfig) (p : PID) : RRConfig :=
  match conf with
  | RREmpty => RRConf (ne_single p) 0
  | RRConf l n => RRConf (ne_cons p l) (S n)
  end.

(** Inserts the spawned PID after a spawn action. *)
Definition newConfByAction: RRConfig -> Action -> RRConfig :=
  fun conf a =>
    match a with
    | ASpawn newPID _ _ _ => insertToConf conf newPID
    | _ => conf
    end.

(** Deletes the current PID; the previous one (cyclically) becomes the
    current, so that `nextConf` steps to the one after the deleted PID. *)
Definition delCurrFromConf: RRConfig -> RRConfig :=
  fun conf =>
    match conf with
    | RREmpty => RREmpty
    | RRConf l n => 
      match delete_nth_ne l n with
      | Some l' => 
        match n with
        | 0 => RRConf l' (pred (length_ne l'))
        | S n' => RRConf l' n'
        end
      | _ => RREmpty
      end
    end.

(** * Initial nodes *)

(** The PIDs used in a node (these cannot be spawned). *)
Definition unavailablePIDs: Node -> gset PID :=
  fun '(eth, prs) =>
    pids_union (allPIDsEther_Interp eth) (allPIDsPool_Interp prs).

(** The node with a single process evaluating the given redex. *)
Definition makeInitialNode: Redex -> Node :=
  fun r =>
    let p := inl ([], r, emptyBox, pids_empty, false) in
    let initPID := pids_fresh (usedPIDsProc_Interp p) in
    (ether_empty, pool_singleton initPID p).

(** The initial node with its round-robin configuration, an upper bound of
    the used PIDs (for `interProcessStepFuncFast`) and the (empty) list of
    source-destination pairs with signals in transit (used by the OCaml
    interpreter). *)
Definition makeInitialNodeConf: Redex -> Node * RRConfig * PID * list (PID * PID) :=
  fun r =>
    let p := inl ([], r, emptyBox, pids_empty, false) in
    let initPID := pids_fresh (usedPIDsProc_Interp p) in
    ((ether_empty, pool_singleton initPID p), RRConf (ne_single initPID) 0, S initPID, []).

(** The initial node with the PID of its only process. *)
Definition makeInitialConfig: Redex -> Node * PID :=
  fun r =>
    let p := inl ([], r, emptyBox, pids_empty, false) in
    let initPID := pids_fresh (usedPIDsProc_Interp p) in
    ((ether_empty, pool_singleton initPID p), initPID).

Open Scope string_scope.

(** An example program: the factorial of 30, computed recursively. *)
Definition ex_Redex : Redex :=
° ELetRec
    [(1,
      ° ECase (˝ VVar 1)
          [([PLit 0%Z], ˝ VLit "true", ˝ VLit 1%Z);
           ([PVar], ˝ VLit "true",
            ° ELet 1
                (° EApp (˝ VFunId (1, 1))
                     [° ECall (˝ VLit "erlang") (˝ VLit "-") [˝ VVar 0; ˝ VLit 1%Z]])
                (° ECall (˝ VLit "erlang") (˝ VLit "*") [˝ VVar 1; ˝ VVar 0]))])]
    (° EApp (˝ VFunId (0, 1)) [˝ VLit 30%Z]).

Close Scope string_scope.

(** A process evaluating `ex_Redex`. *)
Definition ex_Process : Process :=
  inl ([], ex_Redex, emptyBox, pids_empty, false).

(** * Steps of nodes *)

(** TODO: This way of doing things in inefficient.
          To make these 2 function more efficient, take out
          the functions constructing the actions and the interProcessStepFunc
          and incorporate everything they do in these functions. *)

(** The steps of `nodeFullyQualifiedStep`: a non-arrival action of a live
    process, an arrival from `srcPID` to `dstPID`, or the notification of
    the link `dstPID` of the dead process `srcPID`. *)
Inductive Operation :=
  | LiveNonArrival (selfPID : PID) : Operation
  | LiveArrival (srcPID : PID) (dstPID : PID) : Operation
  | DeadSending (srcPID : PID) (dstPID : PID) : Operation
  .

(** A step of the node, given by an `Operation` (see the header). *)
Definition nodeFullyQualifiedStep: Node -> Operation -> option (Node * Action) :=
  fun '(eth, prs) op =>
    match op with
    | LiveNonArrival selfPID =>
      match pool_lookup selfPID prs with
      | Some (inl p) =>
        let a := nonArrivalAction p selfPID (pids_fresh (unavailablePIDs (eth, prs))) in
        match interProcessStepFunc (eth, prs) a selfPID with
        | Some node' => Some (node', a)
        | _ => None
        end
      | _ => None
      end
    | LiveArrival srcPID dstPID =>
      match ether_lookup (srcPID, dstPID) eth with
      | Some (v :: vs) =>
        let a := AArrive srcPID dstPID v in
        match interProcessStepFunc (eth, prs) a dstPID with
        | Some node' => Some (node', a)
        | _ => None
        end
      | _ => None
      end
    | DeadSending srcPID dstPID =>
      match pool_lookup srcPID prs with
      | Some (inr p) =>
        match dead_lookup dstPID p with
        | Some reason =>
          let a := ASend srcPID dstPID (SExit reason true) in
          match interProcessStepFunc (eth, prs) a srcPID with
          | Some node' => Some (node', a)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    end.

(** A step of the node: for a single PID, the non-arrival action of a live
    process, or notifying the first link of a dead process; for a pair of
    PIDs, the arrival of the first signal from the source to the
    destination (see the header). *)
Definition nodeSimpleStep: Node -> PID + (PID * PID) -> option (Node * Action) :=
  fun '(eth, prs) op =>
    match op with
    | inl selfPID => 
      match pool_lookup selfPID prs with
      | Some (inl p) => 
        let a := nonArrivalAction p selfPID (pids_fresh (unavailablePIDs (eth, prs))) in
        match interProcessStepFunc (eth, prs) a selfPID with
        | Some node' => Some (node', a)
        | _ => None
        end
      | Some (inr p) =>
        match deadActions p selfPID with
        | a :: _ =>
          match interProcessStepFunc (eth, prs) a selfPID with
          | Some node' => Some (node', a)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    | inr (srcPID, dstPID) => 
      match ether_lookup (srcPID, dstPID) eth with
      | Some (v :: vs) =>
        let a := AArrive srcPID dstPID v in
        match interProcessStepFunc (eth, prs) a dstPID with
        | Some node' => Some (node', a)
        | _ => None
        end
      | _ => None
      end
    end.

(** A faster variant of `nodeSimpleStep` (used by the OCaml interpreter),
    which inlines the parts of `interProcessStepFunc` it needs. The second
    parameter is an upper bound of the PIDs used so far: `S hiPID` is used as
    the spawned PID, and the result contains the new upper bound.

    NOTE: unlike `interProcessStepFunc`, this function does not check that
    the spawned PID is unused (`usedInPool_Interp`/`usedInEther_Interp`): it
    relies on the caller maintaining that `hiPID` is at least as large as
    every PID of the node. Its equivalence with `interProcessStepFunc` has not
    been proved. *)
Definition interProcessStepFuncFast : Node -> PID -> PID + (PID * PID) -> option (Node * Action * PID) :=
  fun '(eth, prs) hiPID op =>
    match op with
    | inl pid => 
      match pool_lookup pid prs with
      | Some (inl p) => 
        let a := nonArrivalAction p pid (S hiPID) in
        match a with
        | ASend sourcePID destPID sig => 
          if sourcePID =? pid
          then
            match processLocalStepFunc (inl p) a with
            | Some p' => Some (etherAdd_Interp sourcePID destPID sig eth, pool_insert pid p' prs, a, hiPID)
            | _ => None
            end
          else None
        | ASpawn freshPID v1 v2 link_flag => 
          match mk_list v2 with
          | Some l => 
            match create_result_Interp (IApp v1) l with
            | Some (r, eff) =>
              match processLocalStepFunc (inl p) a with
              | Some p' =>
                  Some ((eth,
                  pool_insert freshPID 
                    (inl ([], r, emptyBox, if link_flag 
                                           then pids_singleton pid else pids_empty, false))
                    (pool_insert pid p' prs)), a, S hiPID)
              | _ => None
              end
            | _ => None
            end
          | _ => None
          end
        | ASelf selfPID =>
          if selfPID =? pid
          then
            match processLocalStepFunc (inl p) a with
            | Some p' => Some (eth, pool_insert pid p' prs, a, hiPID)
            | _ => None
            end
          else None
        | τ | ε => 
          match processLocalStepFunc (inl p) a with
          | Some p' => Some ((eth, pool_insert pid p' prs), a, hiPID)
          | _ => None
          end
        | _ => None
        end
      | Some (inr p) =>
        match deadActions p pid with
        | a :: _ =>
          match a with
          | ASend sourcePID destPID sig => 
              if sourcePID =? pid
              then
                match processLocalStepFunc (inr p) a with
                | Some p' => Some (etherAdd_Interp sourcePID destPID sig eth, pool_insert pid p' prs, a, hiPID)
                | _ => None
                end
              else None
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    | inr (srcPID, dstPID) => 
      match pool_lookup dstPID prs with
      | Some p =>
        match ether_lookup (srcPID, dstPID) eth with
        | Some (v :: vs) =>
          let a := AArrive srcPID dstPID v in
            match etherPop_Interp srcPID dstPID eth with
            | Some (t, eth') =>
              match processLocalStepFunc p a with
              | Some p' => Some (eth', pool_insert dstPID p' prs, a, hiPID)
              | _ => None
              end
            | _ => None
            end
        | _ => None
        end
      | _ => None
      end
    end.

(** Attempts to make a τ step with the process `pid` first.
    If this does not succeed, it figures out the proper actions,
    and returns the unchanged node with the list of actions to execute
    (used by the evaluation-tree builder).

    Params:
    node:    Node config
    pid:     Self PID
    Returns: Node config and the action list
*)
Definition nodeTauFirstStep: Node -> PID -> option (Node * list Action) :=
  fun '(eth, prs) pid =>
    match pool_lookup pid prs with
    | Some (inl p) =>
      match processLocalStepTau (inl p) with
      | Some p' => Some ((eth, pool_insert pid p' prs), [])
      | _ =>
        match nonArrivalAction p pid (pids_fresh (unavailablePIDs (eth, prs))) with
        | τ => None
        | a => Some ((eth, prs), [a])
        end
      end
    | Some (inr p) => let al := deadActions p pid in Some ((eth, prs), al)
    | _ => None
    end.

(** * Queries *)

(** Decides whether the process `pid` is dead. *)
Definition isDead: Node -> PID -> bool :=
  fun '(eth, prs) pid =>
    match pool_lookup pid prs with
    | Some (inr p) => true
    | _ => false
    end.

(** Decides whether the process `pid` is dead, and it has already notified
    all of its links. *)
Definition isTotallyDead: Node -> PID -> bool :=
  fun '(eth, prs) pid =>
    match pool_lookup pid prs with
    | Some (inr p) => dead_size p =? 0
    | _ => false
    end.

(** The source-destination pairs with signals in transit. *)
Definition etherNonEmpty: Node -> list (PID * PID) :=
  fun '(eth, prs) =>
    List.filter
      (fun k => match ether_lookup k eth with
                | Some (_ :: _) => true
                | _ => false
                end)
      (ether_domain_toList eth).

(** The PIDs of the processes of the node. *)
Definition currentProcessList: Node -> list PID :=
  fun '(eth, prs) =>
    pids_toList (pool_domain prs).
