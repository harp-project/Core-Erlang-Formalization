From CoreErlang.FrameStack Require Export Frames SubstSemantics.
From CoreErlang.Concurrent Require Export NodeSemantics.
From CoreErlang.Concurrent Require Export ProcessSemantics.
From CoreErlang.Interpreter Require Export InterpreterAux.
From CoreErlang Require Export StrictEqualities.
Import Notations.

(** This file contains the functional definitions equivalent to the three
    layers of semantics, found in "FrameStack/SubstSemantics.v",
    "Concurrent/ProcessSemantics.v" and "Concurrent/NodeSemantics.v".
    The equivalence proofs are found in "Interpreter/Equivalences.v".
    
    A few notes about these functions:
      1) Since there are configurations where no reduction is possible,
         the functions are not total. This is why an "option" is returned.
      2) The order of the pattern matches was decided to give the least number
         of matches needed. This is also why parallel pattern matches 
         (match a, b with ...) were not utilized.
      3) Some of these functions needed definitional equalities between
         values as boolean functions. These were named "Val_eqb_strict",
         "Exp_eqb_strict" and "Signal_eqb_strict", and they were defined in
         "StrictEqualities.v". Since these are equivalent to "=", they are
         swapped with "Prelude.==" during extraction.
      4) Val_eqb (=ᵥ) and Exp_eqb (=ₑ) previously used in this file are NOT
         equivalent to "=". This is because all PIDs in Erlang are considered
         equal. However, for these functions, the stricter version of equality
         was needed in some cases.
      5) There were some cases where Val_eqb (=ᵥ) was sufficient for these
         functions, namely in the "plsAArriveSExit" function. In all these cases,
         values were compared to VLits. For VLits, Val_eqb works the same as
         Val_eqb_strict, so these were replaced so they could also be swapped
         with "Prelude.==" during the extraction process for a tiny efficiency gain.
      6) These functions are equivalent to their inductive counterparts, with one
         exception. The set of observable PIDs (the parameter `O` of the
         inter-process semantics) is not modelled: spawning is only restricted
         by the freshness checks, thus the node-level equivalence holds for
         `O = ∅`. Closedness is not checked by these functions either: if a
         node starts out closed, then the node after a reduction step is
         still closed (see "Concurrent/ClosednessLemmas.v").
      7) The main thing hindering interpreter performance are the substitution
         functions found in "sequentialStepFunc". For more details, see the
         Interpreter paper.
*)

(** * Sequential semantics *)

(** The functional counterpart of the frame-stack semantics `step`
    (`FrameStack/SubstSemantics.v`): the comments name the rule implemented
    by each branch. *)
Definition sequentialStepFunc : FrameStack -> Redex -> option (FrameStack * Redex) :=
  fun fs r =>
    match r with
      (* cool_value *)
      | ˝v => Some (fs, RValSeq [v])
      
      | RValSeq vs =>
          match fs with
          (* eval_cool_let *)
          | (FLet l e2)::xs => match length vs =? l with
                               | true => Some ( xs, RExp (e2.[ list_subst vs idsubst ]) )
                               | _ => None
                               end
          
          (* eval_step_case_match and eval_step_case_not_match *)
          | (FCase1 ((lp,e1,e2)::l))::xs => 
            match match_pattern_list lp vs with
            | Matches vs' =>
                Some ((FCase2 vs e2.[list_subst vs' idsubst] l)::xs,
                RExp (e1.[list_subst vs' idsubst]) )
            | NotMatches => Some ( (FCase1 l)::xs, RValSeq vs )
            | NotSupported => None
            end
          
          (* eval_cool_case_empty *)
          | (FCase1 [])::xs => Some ( xs, RExc if_clause )
          
          (* eval_cool_try_ok *)
          | (FTry vl1 e2 _ e3)::xs => match vl1 =? length vs with
                                      | true => Some ( xs, RExp e2.[ list_subst vs idsubst ] )
                                      | _ => None
                                      end

          (* eval_step_params *)
          | FParams ident vl (e :: el) :: xs => 
              match vs with
              | [v] => Some (FParams ident (vl ++ [v]) el :: xs , RExp e)
              | _ => None
              end
          
          (* eval_cool_params *)
          | FParams ident vl [] ::xs => 
              match vs with
              | [v] => match create_result_Interp ident (vl ++ [v]) with
                       | Some (res, l) => Some (xs, res)
                       | None => None
                       end
              | _ => None
              end
          
          (* eval_heat_call_fun *)
          | FCallMod f el :: xs => 
              match vs with
              | [v] => Some ( FCallFun v el :: xs, RExp f )
              | _ => None
              end
          
          (* eval_heat_call_params *)
          | FCallFun m el :: xs => 
              match vs with
              | [v] => Some ( (FParams (ICall m v) [] el)::xs, RBox )
              | _ => None
              end
          
          (* eval_heat_app2 *)
          | FApp1 el :: xs => 
              match vs with
              | [v] => Some ( (FParams (IApp v) [] el)::xs, RBox )
              | _ => None
              end
          
          (* eval_cool_cons_1 *)
          | (FCons1 hd )::xs => 
              match vs with
              | [v] => Some ( (FCons2 v)::xs, RExp hd )
              | _ => None
              end
          
          (* eval_cool_cons_2 *)
          | (FCons2 tl)::xs => 
              match vs with 
              | [v] => Some ( xs, RValSeq [VCons v tl] )
              | _ => None
              end
          
          (* eval_cool_seq *)
          | (FSeq e2)::xs => 
              match vs with
              | [v] => Some ( xs, RExp e2 )
              | _ => None
              end
          
          (* eval_cool_seg_val *)
          | (FSeg1 size unit type sign endian)::xs =>
              match vs with
              | [v] => Some ( (FSeg2 v unit type sign endian)::xs, RExp size )
              | _ => None
              end

          (* eval_cool_seg_size *)
          | (FSeg2 v unit type sign endian)::xs =>
              match vs with
              | [vsize] => match segment_to_bitstring v vsize unit type endian with
                           | Some r => Some ( xs, r )
                           | None => None
                           end
              | _ => None
              end

          (* eval_step_case_true and eval_step_case_false *)
          | (FCase2 vs' e' l)::xs =>
              match vs with
              | [VLit (Atom str)] =>
                  if String.eqb str "true" then Some ( xs, RExp e' )
                  else Some ((FCase1 l)::xs, RValSeq vs' )
              (* guards evaluating to non-true values fail *)
              | [_] => Some ((FCase1 l)::xs, RValSeq vs' )
              | _ => None
              end
          
          | _ => None
          end
      
      (* eval_heat_values *)
      | EValues el => Some ((FParams IValues [] el)::fs , RBox)
      
      (* eval_heat_tuple *)
      | ETuple el => Some ((FParams ITuple [] el)::fs, RBox )

      (* eval_heat_bin *)
      | EBin el => Some ((FParams IBin [] el)::fs, RBox )

      (* eval_heat_seg *)
      | ESeg seg => Some ((FSeg1 (seg_size seg) (seg_unit seg) (seg_type seg) (seg_sign seg) (seg_endian seg))::fs,
                          RExp (seg_val seg))

      (* eval_heat_map_0 *)
      | EMap [] => Some (fs, RValSeq [VMap []] )
      
      (* eval_heat_map *)
      | EMap ((e1, e2) :: el) =>
          Some ((FParams IMap [] (e2 :: flatten_list el))::fs, RExp e1 )
          
      (* eval_heat_call_mod *)
      | ECall m f el => Some ( FCallMod f el :: fs, RExp m )
      
      (* eval_heat_primop *)
      | EPrimOp f el => Some ( (FParams (IPrimOp f) [] el)::fs, RBox )
      
      (* eval_heat_app *)
      | EApp e l => Some (FApp1 l :: fs, RExp e)
      
      (* eval_heat_cons *)
      | ECons hd tl => Some ( (FCons1 hd)::fs, RExp tl )
      
      (* eval_heat_let *)
      | ELet l e1 e2 => Some ( (FLet l e2)::fs, RExp e1 )
      
      (* eval_heat_seq *)
      | ESeq e1 e2 => Some ( (FSeq e2)::fs, RExp e1 )

      (* eval_cool_fun *)
      | EFun vl e => Some (fs, RValSeq [ VClos [] 0 vl e ])

      (* eval_heat_case *)
      | ECase e l => Some ( (FCase1 l)::fs, RExp e )
      
      (* eval_heat_letrec *)
      | ELetRec l e => let lc := convert_to_closlist (map (fun '(x,y) => (0,x,y)) l) in
                           Some (fs, RExp e.[list_subst lc idsubst] )
      
      (* eval_heat_try *)
      | ETry e1 vl1 e2 vl2 e3 => Some ( (FTry vl1 e2 vl2 e3)::fs, RExp e1 )
      
      | RBox => match fs with
                (* eval_step_params_0 *)
                | FParams ident vl (e::el) ::xs => match ident with
                                              | IMap => None
                                              | _ => Some (FParams ident vl el :: xs, RExp e)
                                              end
                (* eval_cool_params_0 *)
                | FParams ident vl [] ::xs => match ident with
                                              | IMap => None
                                              | _ => match create_result_Interp ident vl with
                                                     | Some (res, l) => Some (xs, res)
                                                     | None => None
                                                     end
                                              end
                | _ => None
                end
      
      | RExc (class, reason, details) =>
          (* eval_cool_try_err *)
          match fs with
          | (FTry vl1 e2 3 e3)::xs =>
              Some ( xs, RExp e3.[ 
                list_subst [exclass_to_value class; reason; details] idsubst ] )
          
          (* eval_prop_exc *)
          | F::xs => match isPropagatable F with
                     | true => Some ( xs, RExc (class, reason, details) )
                     | _ => None
                     end
          
          | _ => None
          end
    end.

(** * Process-local semantics *)

(* ------------------------------------------------------------- *)

(** Sending an exit signal (`p_dead` for dead, `p_exit` for live processes,
    selected by `is_dead`). *)
Definition plsASendSExit :
  PID -> Val -> bool ->
  Process -> option Process :=

  fun ι v is_dead p =>
    if is_dead
    (* p_dead *)
    then
      match p with
      | inr links =>
        match dead_lookup ι links with
        | Some reason =>
          if Val_eqb_strict reason v
           then Some (inr (dead_delete ι links))
           else None
        | _ => None
        end
      | _ => None
      end
    (* p_exit *)
    else
      match p with
      | inl (FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom str_exit))) [VPid ι'] [] :: fs, 
             RValSeq [v'], mb, links, flag) =>
                if String.eqb str_erlang "erlang" && String.eqb str_exit "exit" 
                   && Val_eqb_strict v' v && (ι' =? ι)
                then Some (inl (fs, RValSeq [ttrue], mb, links, flag))
                else None
      | _ => None
      end.

(** Sending a signal to the process `ι` (`p_send`, `p_link`, `p_unlink`, and
    the rules of `plsASendSExit`). *)
Definition processLocalStepASend : PID -> Signal -> Process ->
  option Process :=

  fun ι msg p =>
    match msg with
    (* p_send *)
    | SMessage v =>
      match p with 
      | inl (FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom (str_send)))) [VPid ι'] [] :: fs, 
             RValSeq [v'], mb, links, flag) =>
                if String.eqb str_erlang "erlang" && String.eqb str_send "!"
                then
                  if Val_eqb_strict v' v && (ι' =? ι)
                  then Some (inl (fs, RValSeq [v], mb, links, flag))
                  else None
                else None
      | _ => None
      end
    (* p_link *)
    | SLink =>
      match p with
      | inl (FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom str_link))) [] [] :: fs, 
             RValSeq [VPid ι'], mb, links, flag) =>
                if String.eqb str_erlang "erlang" && String.eqb str_link "link"
                then
                  if (ι' =? ι)
                  then Some (inl (fs, RValSeq [ttrue], mb, pids_insert ι links, flag))
                  else None
                else None
      | _ => None
      end
    (* p_unlink *)
    | SUnlink =>
      match p with
      | inl (FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom str_unlink))) [] [] :: fs, 
             RValSeq [VPid ι'], mb, links, flag) =>
                if String.eqb str_erlang "erlang" && String.eqb str_unlink "unlink"
                then
                  if (ι' =? ι)
                  then Some (inl (fs, RValSeq [ttrue], mb, pids_delete ι links, flag))
                  else None
                else None
      | _ => None
      end
    (* p_dead and p_exit *)
    | SExit v is_dead => plsASendSExit ι v is_dead p
    end.

(* ------------------------------------------------------------- *)

(** The arrival of an exit signal from `source` (`p_exit_drop`,
    `p_exit_terminate` and `p_exit_convert`). *)
Definition plsAArriveSExit :
  PID -> PID -> Val -> bool ->
  Process -> option Process :=
  
  fun source dest reason b p => 
    match p with
    | inl (fs, e, mb, links, flag) =>
      if flag
      then 
        if b
        then 
          if pids_member source links
          then Some (inl (fs, e, mailboxPush mb (VTuple [EXIT; VPid source; reason]), links, true))
          else 
            if dest =? source
            then None
            else Some p
        else
          if Val_eqb_strict reason kill
          then Some (inr (pids_set_to_map killed links))
          else Some (inl (fs, e, mailboxPush mb (VTuple [EXIT; VPid source; reason]), links, true))
      else 
        if dest =? source
        then 
          if b
          then 
            if Val_eqb_strict reason normal
            then Some (inr (pids_set_to_map normal links))
            else
              if pids_member source links
              then Some (inr (pids_set_to_map reason links))
              else None
          else
            if Val_eqb_strict reason kill
            then Some (inr (pids_set_to_map killed links))
            else Some (inr (pids_set_to_map reason links))
        else
          if b
          then
            if Val_eqb_strict reason normal
            then Some p
            else 
              if pids_member source links
              then Some (inr (pids_set_to_map reason links))
              else Some p
          else
            if Val_eqb_strict reason normal
            then Some p
            else
              if Val_eqb_strict reason kill
              then Some (inr (pids_set_to_map killed links))
              else Some (inr (pids_set_to_map reason links))
    | _ => None
    end.

(** The arrival of a signal from `source` to `dest` (`p_arrive`,
    `p_link_arrived`, `p_unlink_arrived`, and the rules of
    `plsAArriveSExit`). *)
Definition processLocalStepAArrive : PID -> PID -> Signal -> Process -> 
  option Process :=

  fun source dest msg p =>
    match msg with
    (* p_arrive *)
    | SMessage v => 
      match p with
      | inl (fs, e, mb, links, flag) => Some (inl (fs, e, mailboxPush mb v, links, flag))
      | _ => None
      end
    (* p_exit_drop, p_exit_terminate and p_exit_convert *)
    | SExit reason b => plsAArriveSExit source dest reason b p
    (* p_link_arrived *)
    | SLink => 
      match p with
      | inl (fs, e, mb, links, flag) => Some (inl (fs, e, mb, pids_insert source links, flag))
      | _ => None
      end
    (* p_unlink_arrived *)
    | SUnlink => 
      match p with
      | inl (fs, e, mb, links, flag) => Some (inl (fs, e, mb, pids_delete source links, flag))
      | _ => None
      end
    end.

(* ------------------------------------------------------------- *)

(** Evaluating `self()` in the process `ι` (`p_self`). *)
Definition processLocalStepASelf : PID -> Process -> option Process :=
  fun ι p =>
    match p with
    (* p_self *)
    | inl (FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom str_self))) [] [] :: fs, 
           RBox, mb, links, flag) =>
              if String.eqb str_erlang "erlang" && String.eqb str_self "self"
              then Some (inl (fs, RValSeq [VPid ι], mb, links, flag))
              else None
    | _ => None
    end.

(* ------------------------------------------------------------- *)

(** Spawning the process `ι` with `spawn` (`p_spawn`, without the arity
    check). *)
Definition plsASpawnSpawn :
  PID -> list (nat * nat * Exp) -> nat -> nat -> Exp -> Val ->
  Process -> option Process :=

  fun ι ext id vars e l p =>
    match p with
    | inl (FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom str_spawn))) [lv] [] :: fs, 
           RValSeq [l'], mb, links, flag) =>
              if String.eqb str_erlang "erlang" && String.eqb str_spawn "spawn"
              then
                if (Val_eqb_strict lv (VClos ext id vars e) && Val_eqb_strict l' l)
                then Some (inl (fs, RValSeq [VPid ι], mb, links, flag))
                else None
              else None
    | _ => None
    end.

(** Spawning the process `ι` with `spawn_link` (`p_spawn_link`, without the
    arity check). *)
Definition plsASpawnSpawnLink :
  PID -> list (nat * nat * Exp) -> nat -> nat -> Exp -> Val ->
  Process -> option Process :=

  fun ι ext id vars e l p =>
    match p with
    | inl (FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom str_spawn_link))) [lv] [] :: fs, 
           RValSeq [l'], mb, links, flag) =>
              if String.eqb str_erlang "erlang" && String.eqb str_spawn_link "spawn_link"
              then
                if (Val_eqb_strict lv (VClos ext id vars e) && Val_eqb_strict l' l)
                then Some (inl (fs, RValSeq [VPid ι], mb, pids_insert ι links, flag))
                else None
              else None
    | _ => None
    end.

(** Spawning the process `ι` (`p_spawn` and `p_spawn_link`): the length of
    the argument list `l` has to be the arity of the closure. *)
Definition processLocalStepASpawn :
  PID -> list (nat * nat * Exp) -> nat -> nat -> Exp -> Val -> bool ->
  Process -> option Process :=
  
  fun ι ext id vars e l l_flag p =>
    match len l with
    | Some vars' =>
      if (vars' =? vars)
      then
        match l_flag with
        (* p_spawn *)
        | false => plsASpawnSpawn ι ext id vars e l p
        (* p_spawn_link *)
        | true => plsASpawnSpawnLink ι ext id vars e l p
        end
      else None
    | _ => None
    end.

(* ------------------------------------------------------------- *)

(** Silent steps: sequential steps (`p_local`), the receive primops
    (`p_recv_peek_message_ok`, `p_recv_next`, `p_remove_message` and the
    `p_recv_wait_timeout_*` rules), and invalid `process_flag` calls
    (`p_set_flag_exc`). *)
Definition processLocalStepTau : Process -> option Process :=
  fun p =>
    match p with
    | inl (fs, e, mb, links, flag) =>
      (* p_local *)
      match sequentialStepFunc fs e with
      | Some (fs', e') => Some (inl (fs', e', mb, links, flag))
      | _ =>
        match fs with
        | FParams (IPrimOp str_primop) [] [] :: fs' => 
          (* p_recv_peek_message_ok *)
          if String.eqb str_primop "recv_peek_message"
          then
            match e with 
            | RBox =>
              match peekMessage mb with
              | Some msg => Some (inl (fs', RValSeq [ttrue;msg], mb, links, flag))
              | _ => None
              end
            | _ => None
            end
          (* p_recv_next *)
          else if String.eqb str_primop "recv_next"
          then
            match e with
            | RBox =>
              match recvNext mb with
              | Some mb' => Some (inl (fs', RValSeq [ok], mb', links, flag))
              | _ => None
              end
            | _ => None
            end
          (* p_remove_message *)
          else if String.eqb str_primop "remove_message"
          then 
            match e with
            | RBox =>
              match removeMessage mb with
              | Some mb' => Some (inl (fs', RValSeq [ok], mb', links, flag))
              | _ => None
              end
            | _ => None
            end
          else if String.eqb str_primop "recv_wait_timeout"
          then
            match e with
            | RValSeq [v] =>
              match v with
              (* p_recv_wait_timeout_new_message *)
              | VLit (Atom str_infinity) => 
                if String.eqb str_infinity "infinity"
                then
                  match mb with
                  | (oldmb, msg :: newmb) => 
                      Some (inl (fs', RValSeq [ffalse], (oldmb, msg :: newmb), links, flag))
                  | _ => None
                  end
                (* p_recv_wait_timeout_invalid *)
                else Some (inl (fs', RExc (timeout_value v), ([], mb.1 ++ mb.2), links, flag))
              (* p_recv_wait_timeout_0 *)
              | VLit 0%Z => Some (inl (fs', RValSeq [ttrue], ([], mb.1 ++ mb.2), links, flag))
              (* p_recv_wait_timeout_invalid *)
              | _ => Some (inl (fs', RExc (timeout_value v), ([], mb.1 ++ mb.2), links, flag))
              end
            | _ => None
            end
          else None
        (* p_set_flag_exc *)
        | FParams (ICall (VLit (Atom str_erlang)) (VLit (Atom str_process_flag))) 
          [VLit (Atom (str_trap_exit))] [] :: fs' =>
          if String.eqb str_erlang "erlang" && String.eqb str_process_flag "process_flag"
             && String.eqb str_trap_exit "trap_exit"
          then
            match e with
            | RValSeq [v] =>
              match bool_from_lit v with
              | None => Some (inl (fs', RExc (badarg v), mb, links, flag))
              | _ => None
              end
            | _ => None
            end
          else None
        | _ => None
        end
      end
    | _ => None
    end.

(* ------------------------------------------------------------- *)

(** Steps that are not confluent with signal arrivals (`p_terminate`,
    `p_terminate_exc`, `p_set_flag` and `p_recv_peek_message_no_message`). *)
Definition processLocalStepEps : Process -> option Process :=
  fun p =>
    match p with
    (* p_terminate *)
    | inl ([], RValSeq [_], _, links, _) =>
        Some (inr (pids_set_to_map normal links))
    (* p_terminate_exc *)
    | inl ([], RExc exc, _, links, _) =>
        Some (inr (pids_set_to_map (make_exit_signal exc) links))
    | inl (FParams ident vl [] :: fs, e, mb, links, flag) =>
      (* p_set_flag *)
      match ident with
      | ICall (VLit (Atom str_erlang)) (VLit (Atom str_process_flag)) =>
        if String.eqb str_erlang "erlang" && String.eqb str_process_flag "process_flag"
        then
          match vl with
          | [VLit (Atom str_trap_exit)] =>
            if String.eqb str_trap_exit "trap_exit"
            then
              match e with
              | RValSeq [v] =>
                match bool_from_lit v with
                | Some y =>
                    Some (inl (fs, RValSeq [lit_from_bool flag], mb, links, y))
                | None => None
                end
              | _ => None
              end
            else None
          | _ => None
          end
        else None
      (* p_recv_peek_message_no_message *)
      | IPrimOp str_recv_peek_message =>
        if String.eqb str_recv_peek_message "recv_peek_message"
        then 
          match vl with
          | [] =>
            match e with
            | RBox => 
              match peekMessage mb with
              | None => Some (inl (fs, RValSeq [ffalse; ErrorVal], mb, links, flag))
              | _ => None
              end
            | _ => None
            end
          | _ => None
          end
        else None
      | _ => None
      end
    | _ => None
    end.

(* ------------------------------------------------------------- *)

(** The functional counterpart of the process-local semantics
    `processLocalStep` (`Concurrent/ProcessSemantics.v`). *)
Definition processLocalStepFunc : Process -> Action -> option Process :=
  fun p a =>
    match a with
    | ASend _ ι msg => processLocalStepASend ι msg p
    | AArrive source dest msg => processLocalStepAArrive source dest msg p
    | ASelf ι => processLocalStepASelf ι p
    | ASpawn ι (VClos ext id vars e) l l_flag =>
        processLocalStepASpawn ι ext id vars e l l_flag p
    | τ => processLocalStepTau p
    | ε => processLocalStepEps p
    | _ => None
    end.

(* ------------------------------------------------------------- *)

(** * Inter-process (node) semantics *)

(** A silent step of the process `pid` of the node (a special case of
    `interProcessStepFunc` with `τ`). *)
Definition interProcessTauStepFunc : Node -> PID -> option Node :=
  fun '(eth, prs) pid =>
    match pool_lookup pid prs with
    | Some p =>
      match processLocalStepTau p with
      | Some p' => Some (eth, pool_insert pid p' prs)
      | _ => None
      end
    | _ => None
    end.

(** The functional counterpart of the inter-process semantics
    `interProcessStep` (`Concurrent/NodeSemantics.v`) with `O = ∅`: the
    branches implement `n_send`, `n_arrive`, `n_spawn` and `n_other`
    (`τ`, `ε` and `ASelf`). *)
Definition interProcessStepFunc : Node -> Action -> PID -> option Node :=
  fun '(eth, prs) a pid =>
    match pool_lookup pid prs with
    | Some p => 
      match a with
      | ASend sourcePID destPID sig => 
        if sourcePID =? pid
        then
          match processLocalStepFunc p a with
          | Some p' => Some (etherAdd_Interp sourcePID destPID sig eth, pool_insert pid p' prs)
          | _ => None
          end
        else None
      | AArrive sourcePID destPID sig => 
        if destPID =? pid
        then
          match etherPop_Interp sourcePID destPID eth with
          | Some (t, eth') =>
            if Signal_eqb_strict sig t
            then
              match processLocalStepFunc p a with
              | Some p' => Some (eth', pool_insert pid p' prs)
              | _ => None
              end
            else None
          | _ => None
          end
        else None
      | ASpawn freshPID v1 v2 link_flag => 
        match mk_list v2 with
        | Some l => 
          match (usedInPool_Interp freshPID prs) || (usedInEther_Interp freshPID eth) with
          | true => None
          | false => 
            match create_result_Interp (IApp v1) l with
            | Some (r, eff) =>
              match processLocalStepFunc p a with
              | Some p' =>
                  Some (eth,
                  pool_insert freshPID 
                    (inl ([], r, emptyBox, if link_flag 
                                           then pids_singleton pid else pids_empty, false))
                    (pool_insert pid p' prs))
              | _ => None
              end
            | _ => None
            end
          end
        | _ => None
        end
      | ASelf selfPID =>
        if selfPID =? pid
        then
          match processLocalStepFunc p a with
          | Some p' => Some (eth, pool_insert pid p' prs)
          | _ => None
          end
        else None
      | _ => 
        match processLocalStepFunc p a with
        | Some p' => Some (eth, pool_insert pid p' prs)
        | _ => None
        end
      end
    | _ => None
    end.
