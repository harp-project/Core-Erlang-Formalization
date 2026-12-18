(**
  This file formalises the dead code elimination in `do` expressions
  (implemented in the [constant folding optimisation for Core Erlang in the
  Erlang/OTP compiler](https://github.com/erlang/otp/blob/154da2c638250cd53308a181abb21a370f682dc3/lib/compiler/src/sys_core_fold.erl#L255)), and proves its correctness.
*)

From CoreErlang.FrameStack Require Export SubstSemanticsLemmas
                                          CIU
                                          CTX
                                          Compatibility.
Require Export Basics.

Import ListNotations.

Definition is_exit_bif (modu func : string) (n : nat) : bool :=
match convert_string_to_code (modu, func) with
| BThrow | BExit => Nat.eqb n 1
| BError => Nat.eqb n 1 || Nat.eqb n 2
| _ => false
end.

Definition is_safe (modu func : string) (n : nat) : bool :=
match convert_string_to_code (modu, func) with
| BEq | BTypeEq | BNeq | BTypeNeq
| BLe | BLt | BGe | BGt           => Nat.eqb n 2
(**)
| BIsAtom | BIsNumber | BIsBoolean | BIsInteger
| BIsBinary | BIsBitstring => Nat.eqb n 1
(* TODO: rest of the bifs in erl_bifs.erl *)
| _ => false
end.

Fixpoint will_fail (e : Exp) : bool :=
match e with
| ELet _ e1 e2 => will_fail e1 || will_fail e2
| EPrimOp name _  => match convert_primop_to_code name with
                     | PMatchFail => true
                     | _ => false
                     end
| ECall (VVal (VLit (Atom modu))) (VVal (VLit (Atom func))) args =>
   is_exit_bif modu func (length args)
| _ => false
end.

Fixpoint is_safe_simple (e : Exp) : bool :=
match e with
| VVal (VFunId _) => false
| VVal _          => true
| EExp (ECons e1 e2) => is_safe_simple e1 && is_safe_simple e2
| EExp (ETuple l) => forallb is_safe_simple l
| EExp (ECall (VVal (VLit (Atom modu))) (VVal (VLit (Atom func))) args) =>
  is_safe modu func (length args) (* TODO: missing parts *) &&
  forallb is_safe_simple args (* NOTE: this is missing from the compiler
                                 which uses useless call elimination
                                 instead *)
| _ => false
end.

Fixpoint seq_elim (e : Exp) : Exp :=
    match e with
    | VVal v => VVal v
    | EExp nv =>
      match nv with
      | EFun vl body =>
          EExp (EFun vl (seq_elim body))
      | EValues l =>
          EExp (EValues (map (fun x => seq_elim x) l))
      | ECons hd tl =>
          EExp (ECons (seq_elim hd) (seq_elim tl))
      | ETuple l =>
          EExp (ETuple (map (fun x => seq_elim x) l))
      | EMap l =>
          EExp (EMap (map (fun '(a,b) => (seq_elim a, seq_elim b)) l))
      | ECall m f l =>
          EExp (ECall (seq_elim m) (seq_elim f) (map (fun x => seq_elim x) l))
      | EPrimOp fn l =>
          EExp (EPrimOp fn (map (fun x => seq_elim x) l))
      | EApp e0 l =>
          EExp (EApp (seq_elim e0) (map (fun x => seq_elim x) l))
      | ECase e0 branches =>
          let e0' := seq_elim e0 in
          let branches' := map (fun '(p,g,b) => (p, seq_elim g, seq_elim b)) branches in
          EExp (ECase e0' branches')
      | ELet n e1 e2 =>
          EExp (ELet n (seq_elim e1) (seq_elim e2))
      | ESeq e1 e2 =>
          (* First fold the left part *)
          let e1' := seq_elim e1 in
          let e2' := seq_elim e2 in
            if will_fail e1' then e1'
            else
              match is_safe_simple e1' (* , is_safe_simple e2' *) with
              | true (* , _ *)      => e2'
              (* | false, true  => e1' <- this only needs to be done
                                          when using 'effect' *)
              | false (* , false *) => ESeq e1' e2'
              end
      | ELetRec l ebody =>
          let l' := map (fun '(n, e0) => (n, seq_elim e0)) l in
          EExp (ELetRec l' (seq_elim ebody))
      | ETry e1 vl1 e2 vl2 e3 =>
          EExp (ETry (seq_elim e1) vl1 (seq_elim e2) vl2 (seq_elim e3))
      | EBin l =>
          EExp (EBin (map (fun x => seq_elim x) l))
      | ESeg (Build_Segment val size u t s e) =>
        EExp (ESeg {| seg_val := seq_elim val; seg_size := seq_elim size;
                      seg_unit := u; seg_type := t; seg_sign := s; seg_endian := e |})
      end
    end.

(** The size of a list element is bounded by the summed size of the list. *)
Local Lemma list_sum_map_in {A} (f : A -> nat) x l :
  In x l -> f x <= list_sum (map f l).
Proof.
  intros Hin. apply in_split in Hin as (l1 & l2 & ->).
  rewrite map_app, list_sum_app. simpl. lia.
Qed.

(** Solves the size constraints of the induction hypotheses given by
    `size_exp_ind`, possibly for an element of a nested list. *)
Local Ltac solve_size :=
  simpl in *;
  repeat match goal with
  | [H : In ?x ?l |- context [list_sum (map ?f ?l)]] =>
    apply (list_sum_map_in f) in H; simpl in H
  end; lia.

Lemma will_fail_subst:
  forall e ξ,
    will_fail e = true ->
    will_fail e.[ξ] = true.
Proof.
  induction e as [e IH] using size_exp_ind.
  destruct e; simpl; intros ξ Hfail.
  assumption.
  destruct e; simpl in *; try assumption.
  {
    destruct m; simpl in *; try congruence.
    destruct e; simpl in *; try congruence.
    destruct l0; simpl in *; try congruence.
    destruct f; simpl in *; try congruence.
    destruct e; simpl in *; try congruence.
    destruct l0; simpl in *; try congruence.
    by rewrite length_map.
  }
  {
    apply orb_true_iff in Hfail as [Hfail | Hfail]; apply orb_true_iff.
    * left. apply IH; [solve_size | assumption].
    * right. apply IH; [solve_size | assumption].
  }
  {
    destruct seg; simpl in *.
    assumption.
  }
Qed.

Lemma is_safe_simple_subst:
  forall e Γ ξ,
    SUBSCOPE Γ ⊢ ξ ∷ 0 ->
    EXP Γ ⊢ e ->
    is_safe_simple e = true ->
    is_safe_simple e.[ξ] = true.
Proof.
  induction e as [e IH] using size_exp_ind.
  destruct e; simpl; intros Γ ξ Hξ He Hsafe.
  * destruct e; simpl in *; try assumption.
    - inv He. inv H1. specialize (Hξ n ltac:(lia)).
      destruct ξ.
      + destruct v; try reflexivity. inv Hξ. lia.
      + reflexivity.
    - inv Hsafe.
  * destruct e; simpl in *; try assumption.
    - apply andb_true_iff in Hsafe as [Hsafe1 Hsafe2].
      destruct_scopes. apply andb_true_iff. split.
      + eapply IH; [solve_size | eassumption..].
      + eapply IH; [solve_size | eassumption..].
    - inv He. inv H1. apply indexed_to_forall in H2 as Hl.
      apply forallb_forall. intros x Hx.
      apply in_map_iff in Hx as [newx [<- Hx]].
      rewrite forallb_forall in Hsafe. rewrite List.Forall_forall in Hl.
      eapply IH; [solve_size | eassumption | by apply Hl | by apply Hsafe].
    - destruct m; simpl in *; try congruence.
      destruct e; simpl in *; try congruence.
      destruct l0; simpl in *; try congruence.
      destruct f; simpl in *; try congruence.
      destruct e; simpl in *; try congruence.
      destruct l0; simpl in *; try congruence.
      rewrite length_map.
      apply andb_true_iff in Hsafe as [Hsafe Hsafel].
      apply andb_true_iff. split. assumption.
      inv He. inv H1. apply indexed_to_forall in H4 as Hl.
      apply forallb_forall. intros x Hx.
      apply in_map_iff in Hx as [newx [<- Hx]].
      rewrite forallb_forall in Hsafel. rewrite List.Forall_forall in Hl.
      eapply IH; [solve_size | eassumption | by apply Hl | by apply Hsafel].
    - destruct seg; simpl in *. assumption.
Qed.

(** The opposite directions of `scoped_case_Forall`, `scoped_letrec_Forall`
    and `scoped_map_Forall`: `Forall`-style scoping premises for the nested
    lists. *)
Local Lemma scoped_case_inv Γ e l :
  EXP Γ ⊢ ° ECase e l ->
  EXP Γ ⊢ e /\
  Forall (fun '(p, g, b) =>
    Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ b) l.
Proof.
  intros Hcase. inversion Hcase as [|? ? Hcase']; subst.
  inversion Hcase' as [| | | | | | | |? ? ? He Hg Hb Hp| | | | | |]; subst.
  split; [assumption|].
  apply indexed_to_forall with (def := ([], ˝VNil, ˝VNil)). intros i Hi.
  specialize (Hg i Hi). specialize (Hb i Hi). specialize (Hp i Hi).
  setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in Hg.
  setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in Hb.
  setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in Hp.
  destruct (nth i l _) as [[p g] b]; simpl in *.
  split; [|by split].
  by apply indexed_to_forall with (def := PNil).
Qed.

Local Lemma scoped_letrec_inv Γ l e :
  EXP Γ ⊢ ° ELetRec l e ->
  Forall (fun '(vl, b) => EXP length l + vl + Γ ⊢ b) l /\ EXP length l + Γ ⊢ e.
Proof.
  intros Hrec. destruct_scopes. split; [|assumption].
  apply indexed_to_forall with (def := (0, ˝VNil)). intros i Hi.
  apply H3 in Hi.
  setoid_rewrite map_nth with (d := (0, ˝VNil)) in Hi.
  by destruct nth.
Qed.

Local Lemma scoped_map_inv Γ l :
  EXP Γ ⊢ ° EMap l ->
  Forall (PBoth (fun e => EXP Γ ⊢ e)) l.
Proof.
  intros Hmap. destruct_scopes.
  eapply Forall_impl; [|exact (Forall_pair _ _ _ _ _ H0 H3)].
  by intros [k v].
Qed.

(** `seq_elim` preserves the scopes of expression lists, if it preserves the
    scopes of their elements. *)
Local Lemma seq_elim_nth_scope Γ l :
  (forall e, In e l -> EXP Γ ⊢ e -> EXP Γ ⊢ seq_elim e) ->
  (forall i, i < length l -> EXP Γ ⊢ nth i l (˝VNil)) ->
  forall i, i < length (map seq_elim l) -> EXP Γ ⊢ nth i (map seq_elim l) (˝VNil).
Proof.
  intros Helim Hl. apply indexed_to_forall in Hl. apply indexed_to_forall.
  rewrite List.Forall_map. rewrite List.Forall_forall in *. auto.
Qed.

Lemma closed_seq_elim Γ e :
  EXP Γ ⊢ e -> EXP Γ ⊢ (seq_elim e).
Proof.
  revert Γ. induction e as [e IH] using size_exp_ind. intros Γ He.
  destruct e as [v | e]; [assumption|].
  destruct e; simpl.
  * destruct_scopes. do 2 constructor. apply IH; [solve_size | assumption].
  * destruct_scopes. do 2 constructor. apply seq_elim_nth_scope; [|assumption].
    intros e He. apply IH. solve_size.
  * destruct_scopes. do 2 constructor; apply IH; solve [solve_size | assumption].
  * destruct_scopes. do 2 constructor. apply seq_elim_nth_scope; [|assumption].
    intros e He. apply IH. solve_size.
  * apply scoped_map_inv in He as Hl. rewrite List.Forall_forall in Hl.
    apply scoped_map_Forall, List.Forall_map, List.Forall_forall.
    intros [k v] Hin. destruct (Hl _ Hin) as [Hk Hv].
    split; apply IH; solve [solve_size | assumption].
  * destruct_scopes. do 2 constructor.
    2-3: apply IH; solve [solve_size | assumption].
    apply seq_elim_nth_scope; [|assumption].
    intros e He. apply IH. solve_size.
  * destruct_scopes. do 2 constructor. apply seq_elim_nth_scope; [|assumption].
    intros e He. apply IH. solve_size.
  * destruct_scopes. do 2 constructor.
    1: apply IH; solve [solve_size | assumption].
    apply seq_elim_nth_scope; [|assumption].
    intros e' He'. apply IH. solve_size.
  * apply scoped_case_inv in He as [He Hl]. rewrite List.Forall_forall in Hl.
    apply scoped_case_Forall. apply IH; [solve_size | assumption].
    apply List.Forall_map, List.Forall_forall.
    intros [[p g] b] Hin. destruct (Hl _ Hin) as (Hp & Hg & Hb).
    split_and!; [assumption | apply IH; solve [solve_size | assumption]..].
  * destruct_scopes. do 2 constructor; apply IH; solve [solve_size | assumption].
  * (* Sequences: the only tricky case *)
    destruct_scopes.
    case_match; [|case_match].
    3: do 2 constructor.
    all: apply IH; solve [solve_size | assumption].
  * apply scoped_letrec_inv in He as [Hl He]. rewrite List.Forall_forall in Hl.
    apply scoped_letrec_Forall; rewrite length_map.
    2: apply IH; [solve_size | assumption].
    apply List.Forall_map, List.Forall_forall.
    intros [vl b] Hin. apply IH; [solve_size | exact (Hl _ Hin)].
  * destruct_scopes. do 2 constructor; apply IH; solve [solve_size | assumption].
  * destruct_scopes. do 2 constructor. apply seq_elim_nth_scope; [|assumption].
    intros e He. apply IH. solve_size.
  * destruct seg. destruct_scopes. simpl in *.
    do 2 constructor; simpl; apply IH; solve [solve_size | assumption].
Qed.

Lemma subst_preserves_size :
  forall e ξ,
    size_exp (e.[ξ]) = size_exp e.
Proof.
  induction e as [e IH] using size_exp_ind. intros ξ.
  assert (forall l, (forall x, In x l -> size_exp x < size_exp e) ->
    list_sum (map size_exp (map (subst ξ) l)) = list_sum (map size_exp l)) as Hlist. {
    intros l Hl. rewrite map_map. f_equal. apply map_ext_in. auto.
  }
  destruct e; simpl in *; try congruence;
  destruct e; simpl in *; try congruence.
  * rewrite IH; lia.
  * rewrite Hlist; [lia|]. intros x Hin. solve_size.
  * rewrite !IH; lia.
  * rewrite Hlist; [lia|]. intros x Hin. solve_size.
  * rewrite map_map. do 2 f_equal.
    apply map_ext_in. intros [e1 e2] Hin. simpl. rewrite !IH; solve_size.
  * rewrite !IH, Hlist; try lia. intros x Hin. solve_size.
  * rewrite Hlist; [lia|]. intros x Hin. solve_size.
  * rewrite IH, Hlist; try lia. intros x Hin. solve_size.
  * rewrite IH, map_map by lia. do 3 f_equal.
    apply map_ext_in. intros [[p g] b] Hin. simpl. rewrite !IH; solve_size.
  * rewrite !IH; lia.
  * rewrite !IH; lia.
  * rewrite IH, map_map by lia. do 3 f_equal.
    apply map_ext_in. intros [vl b] Hin. simpl. rewrite IH; solve_size.
  * rewrite !IH; lia.
  * rewrite Hlist; [lia|]. intros x Hin. solve_size.
  * destruct seg. simpl in *. rewrite !IH; lia.
Qed.

Lemma will_fail_exception :
  forall e res, will_fail e = true ->
    ⟨[], e⟩ -->* res ->
    exists exc, res = RExc exc.
Proof.
  induction e as [e IH] using size_exp_ind. intros res.
  destruct e; simpl; try congruence.
  destruct e; simpl; try congruence.
  * destruct m; simpl; try congruence.
    destruct e; simpl; try congruence.
    destruct l0; simpl; try congruence.
    destruct f; simpl; try congruence.
    destruct e; simpl; try congruence.
    destruct l0; simpl; try congruence.
    intros Hexit [k [Hres D]].
    inv D. inv_result.
    inv H. inv H0.
    inv H. inv H1.
    inv H. inv H0.
    inv H. inv H1.
    inv H. inv H0.
    unfold is_exit_bif in Hexit.
    destruct l as [|e1 [|e2 [|e3 l]]].
    - (* no parameters: not an exit BIF *)
      case_match; simpl in Hexit; congruence.
    - (* one parameter *)
      assert (forall v, exists exc, eval s s0 [v] = Some (RExc exc, None)) as Hexc. {
        intros v. unfold eval, eval_error.
        destruct (convert_string_to_code (s, s0)); simpl in Hexit; try congruence.
        all: by eexists.
      }
      inv H.
      apply step_rt_split in H1 as (r & k' & Hr & _ & _ & D); [|assumption].
      inv Hr; inv D; inv H0.
      + inv H3. by eexists. inv H0.
      + destruct (Hexc v) as [exc Heq]. simpl in H9. rewrite Heq in H9. inv H9.
        inv H3. by eexists. inv H0.
    - (* two parameters *)
      assert (forall v1 v2, exists exc, eval s s0 [v1; v2] = Some (RExc exc, None)) as Hexc. {
        intros v1 v2. unfold eval, eval_error.
        destruct (convert_string_to_code (s, s0)); simpl in Hexit; try congruence.
        by eexists.
      }
      inv H.
      apply step_rt_split in H1 as (r & k' & Hr & _ & _ & D); [|assumption].
      inv Hr; inv D; inv H0.
      + inv H3. by eexists. inv H0.
      + apply step_rt_split in H3 as (r & k'' & Hr & _ & _ & D); [|assumption].
        inv Hr; inv D; inv H1.
        ** inv H4. by eexists. inv H1.
        ** destruct (Hexc v v0) as [exc Heq]. simpl in H10. rewrite Heq in H10. inv H10.
           inv H4. by eexists. inv H1.
    - (* too many parameters: not an exit BIF *)
      case_match; simpl in Hexit; congruence.
  * intros Hexit [k [Hres D]]. case_match; try congruence.
    inv D. inv_result.
    inv H0. clear IH.
    revert k0 res Hres H1.
    remember [] as vals. clear Heqvals. revert vals.
    (* induction - TODO separate it *)
    induction l; intros.
    { (* empty par list remainder *)
      inv H1. inv H0.
      cbn in H8. unfold primop_eval in H8.
      unfold eval_primop_error in H8.
      rewrite H in H8.
      destruct vals; try congruence.
      destruct vals; try congruence.
      (* match_fail with one argument: an exception, also for function_clause *)
      1: repeat case_match; inv H8; inv H2; first [by eexists | inv H0].
      (* more arguments: not reducible *)
      1: repeat case_match; congruence.
    }
    inv H1. inv H0.
    apply step_rt_split in H2 as (resa & ka & Hresa & _ & _ & D); [|assumption].
    inv Hresa; inv D; inv H1.
    { inv H4. by eexists. inv H1. }
    - (* more than 1 param in the remainder *)
      ospecialize* (IHl _ _ _ Hres).
      { econstructor. constructor. congruence. eassumption. }
      assumption.
    - (* only 1 param in the remainder - same as in empty list *)
      cbn in H11. unfold primop_eval in H11.
      unfold eval_primop_error in H11.
      rewrite H in H11.
      destruct vals; simpl in *; try congruence.
      + repeat case_match; inv H11; inv H4; first [by eexists | inv H1].
      + destruct (vals ++ [v]) eqn:ERROR.
        1: apply app_eq_nil in ERROR as [_ ERROR]; congruence.
        1: repeat case_match; congruence.
  * intros Hfail [k [Hres D]].
    inv D. inv_result.
    inv H.
    apply step_rt_split in H0 as (rese & ke & Hrese & Heval & _ & D); [|assumption].
    apply orb_true_iff in Hfail as [Hfail | Hfail].
    - pose proof (IH e1 ltac:(solve_size) rese Hfail (ex_intro _ ke (conj Hrese Heval))) as [exc ->].
      inv D. inv H0. inv H3. by eexists. inv H0.
    - inv Hrese; inv D; inv H0.
      + inv H3. by eexists. inv H0.
      + refine (IH e2.[list_subst vs idsubst] _ res _ (ex_intro _ _ (conj Hres H3))).
        ** rewrite subst_preserves_size. solve_size.
        ** by apply will_fail_subst.
Qed.

Lemma is_safe_eval :
  forall m f n, is_safe m f n = true -> forall vals, length vals = n ->
    exists v eff, eval m f vals = Some (RValSeq [v], eff).
Proof.
  intros. unfold is_safe in H. case_match; try congruence.
  all: apply Nat.eqb_eq in H; subst.
  all: destruct vals; try by simpl in H0; congruence.
  all: destruct vals; try by simpl in H0; congruence.
  all: try destruct vals; try by simpl in H0; congruence.
  all: clear H0.
  all: unfold eval; rewrite H1.
  all: unfold eval_equality, eval_cmp, eval_check; rewrite H1.
  all: case_match; try by do 2 eexists.
  all: case_match; try by do 2 eexists.
Qed.

(* TODO: refactor *)
Lemma is_safe_simple_no_effects_core:
  forall e, is_safe_simple e = true ->
    exists v, ⟨[], e⟩  -->* RValSeq [v]. (* TODO: no side effects - labeled termination needed *)
Proof.
  induction e as [e IH] using size_exp_ind.
  destruct e; simpl; try congruence.
  * intros. destruct e; try congruence; eexists; econstructor; split.
    all: try do_step; try constructor.
  * destruct e; simpl; try congruence.
    - intros Hsafe.
      apply andb_true_iff in Hsafe as [Hsafe1 Hsafe2].
      apply IH in Hsafe1 as [v1 [k1 [_ Heval1]]]; [|solve_size].
      apply IH in Hsafe2 as [v2 [k2 [_ Heval2]]]; [|solve_size].
      do 2 eexists. split.
      2: {
        do_step. eapply transitive_eval. eapply frame_indep_nil in Heval2. exact Heval2.
        do_step. eapply transitive_eval. eapply frame_indep_nil in Heval1. exact Heval1.
        do_step.
        constructor.
      }
      constructor.
    - intros Hsafe.
      assert (X : forall vals,
        exists v, ⟨[FParams ITuple vals l], RBox⟩ -->* RValSeq [v]). {
        induction l; intros.
        { (* final step *)
          do 2 eexists. split. constructor.
          econstructor. econstructor. congruence. reflexivity. constructor.
        }
        {  (* inductive case *)
          destruct l.
          (* singleton l *)
          * simpl in Hsafe. rewrite andb_true_r in Hsafe.
            apply IH in Hsafe as [v [k [_ Heval]]]; [|solve_size].
            do 2 eexists. split. constructor.
            econstructor. econstructor. congruence.
            eapply frame_indep_nil in Heval. eapply transitive_eval. exact Heval.
            econstructor. econstructor. reflexivity. constructor.
          * (* non-singleton l *)
            simpl in Hsafe. apply andb_true_iff in Hsafe as [Hsafe Hsafel].
            apply IH in Hsafe as [v [k [_ Heval]]]; [|solve_size].
            ospecialize* IHl. 1: { intros e' He'. apply IH. solve_size. }
            1: by simpl.
            {
              destruct IHl as [v' [k' [Hv' D]]]. inv D. inv H.
              do 2 eexists. split. constructor.
              do_step. eapply transitive_eval. eapply frame_indep_nil in Heval. exact Heval.
              do_step. exact H0.
            }
        }
      }
      specialize (X []) as [v [k [Hv X]]].
      do 2 eexists. split. constructor.
      {
        do_step.
        exact X.
      }
    - intros Hsafe.
      destruct m; simpl; try congruence.
      destruct e; simpl; try congruence.
      destruct l0; simpl; try congruence.
      destruct f; simpl; try congruence.
      destruct e; simpl; try congruence.
      destruct l0; simpl; try congruence.
      apply andb_true_iff in Hsafe as [Hsafe Hsafel].
      assert (X : forall vals, is_safe s s0 (length l + length vals) = true ->
        exists v, ⟨[FParams (ICall (VLit s) (VLit s0)) vals l], RBox⟩ -->* RValSeq [v]). {

        assert (forall vals s s0, is_safe s s0 (length vals) = true -> exists a b, Some (RValSeq [a], b) = create_result (ICall (VLit s) (VLit s0)) vals) as IS. {
            intros.
            unfold is_safe in H. unfold create_result, eval.
            case_match; try congruence.
            all: unfold eval_equality, eval_cmp, eval_check; rewrite H0.
            all: destruct vals; simpl in H; try congruence.
            all: try destruct vals; simpl in H; try congruence.
            all: try destruct vals; simpl in H; try congruence.
            all: repeat case_match.
            all: by do 2 eexists.
          }

        clear Hsafe. induction l; intros vals Hsafe.
        { (* final step *)
          specialize (IS vals s s0 Hsafe) as [? [? ?]].
          do 2 eexists. split. constructor.
          econstructor. econstructor. congruence. eassumption. constructor.
        }
        {  (* inductive case *)
          destruct l.
          (* singleton l *)
          * simpl in Hsafel. rewrite andb_true_r in Hsafel.
            apply IH in Hsafel as [v [k [_ Heval]]]; [|solve_size].
            specialize (IS (vals ++ [v]) s s0) as [? [? ?]].
            { rewrite length_app; simpl in Hsafe. simpl. by rewrite Nat.add_comm. }
            do 2 eexists. split. constructor.
            econstructor. econstructor. congruence.
            eapply frame_indep_nil in Heval. eapply transitive_eval. exact Heval.
            econstructor. econstructor. eassumption. constructor.
          * (* non-singleton l *)
            simpl in Hsafel. apply andb_true_iff in Hsafel as [Hsafea Hsafel].
            apply IH in Hsafea as [v [k [_ Heval]]]; [|solve_size].
            ospecialize* IHl. 1: { intros e' He'. apply IH. solve_size. }
            1: by simpl.
            2: {
              destruct IHl as [v' [k' [Hv' D]]]. inv D. inv H.
              do 2 eexists. split. constructor.
              do_step. eapply transitive_eval. eapply frame_indep_nil in Heval. exact Heval.
              do_step. exact H0.
            }
            simpl in *. rewrite length_app. simpl.
            by replace (S (length l + (length vals + 1))) with
              (S (S (length l + length vals))) by lia.
        }
      }
      specialize (X [] ltac:(simpl; by rewrite Nat.add_0_r)) as [v [k [Hv X]]].
      do 2 eexists. split. constructor.
      {
        do 5 do_step.
        exact X.
      }
Unshelve.
  all: try apply VNil.
  all: try apply None.
Qed.

Lemma is_safe_simple_no_effects:
  forall e res, is_safe_simple e = true ->
    ⟨[], e⟩  -->* res -> (* TODO: no side effects - labeled termination needed *)
    exists v, res = RValSeq [v].
Proof.
  induction e as [e IH] using size_exp_ind.
  destruct e; simpl; try congruence.
  * intros. destruct H0 as [? [? ?]]. destruct e; try congruence.
    all: inv H1; (try by inv_result);
      inv H2; inv H3.
    all: try by eexists.
    all: inv H.
  * destruct e; simpl; try congruence.
    - intros res Hsafe [k [Hres D]].
      apply andb_true_iff in Hsafe as [Hsafe1 Hsafe2].
      inv D. inv_result.
      inv H.
      apply step_rt_split in H0 as (restl & ktl & Hrestl & Htl & _ & D); [|assumption].
      pose proof (IH tl ltac:(solve_size) _ Hsafe2 (ex_intro _ ktl (conj Hrestl Htl))) as [vtl ->].
      inv D. inv H0.
      apply step_rt_split in H3 as (reshd & khd & Hreshd & Hhd & _ & D); [|assumption].
      pose proof (IH hd ltac:(solve_size) _ Hsafe1 (ex_intro _ khd (conj Hreshd Hhd))) as [vhd ->].
      inv D. inv H1. inv H4. 2: { inv H1. } by eexists.
    - intros res Hsafe [k [Hres D]].
      inv D. inv_result. inv H.
      (* induction - TODO separate it *)
      remember [] as vals in H0. clear Heqvals.
      revert k0 vals res H0 Hres.
      induction l; intros.
      { (* final step *)
        inv H0. inv H. cbn in H7. inv H7.
        inv H1. 2: { inv H. } by eexists.
      }
      inv H0. inv H.
      simpl in Hsafe. apply andb_true_iff in Hsafe as [Hsafea Hsafe].
      apply step_rt_split in H1 as (resa & ka & Hresa & Ha & _ & D); [|assumption].
      pose proof (IH a ltac:(solve_size) _ Hsafea (ex_intro _ ka (conj Hresa Ha))) as [va ->].
      inv D. inv H0.
      + (* params remain *)
        eapply IHl.
        { intros e' He'. apply IH. solve_size. }
        { assumption. }
        { econstructor. constructor. congruence. eassumption. }
        { assumption. }
      + (* final step *)
        cbn in H10. inv H10.
        inv H3. 2: { inv H0. } by eexists.
    - intros res Hsafe Heval.
      destruct m; simpl; try congruence.
      destruct e; simpl; try congruence.
      destruct l0; simpl; try congruence.
      destruct f; simpl; try congruence.
      destruct e; simpl; try congruence.
      destruct l0; simpl; try congruence.
      apply andb_true_iff in Hsafe as [Hsafe Hsafel].
      destruct Heval as [k [Hres D]].
      (* decompose evaluation *)
      inv D. inv_result. inv H.
      inv H0. inv H.
      inv H1. inv H.
      inv H0. inv H.
      inv H1. inv H.
      (* induction - TODO separate it *)
      remember [] as vals in H0.
      assert (length l = length l + length vals) as Hlen by (subst vals; slia).
      clear Heqvals. rewrite Hlen in Hsafe. clear Hlen.
      revert k0 vals res H0 Hres Hsafe.
      induction l; intros.
      { (* final step *)
        inv H0. inv H. cbn in H7.
        pose proof is_safe_eval _ _ _ Hsafe vals eq_refl as [v [eff Heq]].
        rewrite Heq in H7. inv H7.
        inv H1. by eexists. inv H.
      }
      inv H0. inv H.
      simpl in Hsafel. apply andb_true_iff in Hsafel as [Hsafea Hsafel].
      apply step_rt_split in H1 as (resa & ka & Hresa & Ha & _ & D); [|assumption].
      pose proof (IH a ltac:(solve_size) _ Hsafea (ex_intro _ ka (conj Hresa Ha))) as [va ->].
      inv D. inv H0.
      + (* params remain *)
        eapply IHl.
        { intros x Hx. apply IH. solve_size. }
        { assumption. }
        { econstructor. constructor. congruence. eassumption. }
        { assumption. }
        { clear -Hsafe. simpl in *. rewrite length_app. simpl.
          by replace (S (length el + (length vals + 1))) with
            (S (S (length el + length vals))) by lia. }
      + (* final step *)
        cbn in H10.
        pose proof is_safe_eval _ _ _ Hsafe (vals ++ [va]) ltac:(rewrite length_app; slia) as [v [eff Heq]].
        rewrite Heq in H10. inv H10.
        inv H3. by eexists. inv H0.
Qed.

(** An exception is never CIU-below a value sequence. *)
Lemma CIU_exc_not_valseq :
  forall (e : Exception) (vs : ValSeq),
    CIU e vs -> False.
Proof.
  intros. destruct H as [? [? H]].
  ospecialize* (H [FTry (length vs) (°inf) 3 (˝VNil)]).
  * split.
    - constructor; constructor. constructor. apply inf_scope. do 2 constructor.
    - constructor; constructor.
  * eexists. destruct e as [[? ?] ?]. constructor.
    do 3 constructor.
  * inv H. inv H2.
    rewrite closed_ignores_sub in H10. 2: constructor; apply inf_scope.
    by apply inf_diverges in H10.
Qed.

(** If every element of a list is related to its transformed counterpart in
    both directions, then so are the original and the transformed lists. *)
Local Lemma biforall_map_both {A} (P : A -> A -> Prop) (f : A -> A) l :
  (forall x, In x l -> P x (f x) /\ P (f x) x) ->
  list_biforall P l (map f l) /\ list_biforall P (map f l) l.
Proof.
  induction l as [|x l IHl]; simpl; intros Hl; [by split|].
  destruct (Hl x) as [Hx1 Hx2]; [by left|].
  destruct IHl as [Hl1 Hl2]; [by auto|].
  split; by constructor.
Qed.

(** The premises of the congruence rules about expression lists hold for `l`
    and `map seq_elim l`, if the elements of `l` satisfy the optimisation's
    correctness theorem (`seq_optim`). *)
Local Lemma seq_optim_list Γ l :
  (forall e, In e l -> EXP Γ ⊢ e ->
    CIU_open Γ e (seq_elim e) /\ CIU_open Γ (seq_elim e) e) ->
  Forall (fun e => EXP Γ ⊢ e) l ->
  Forall (fun e => EXP Γ ⊢ e) (map seq_elim l) /\
  list_biforall (fun e1 e2 : Exp => CIU_open Γ e1 e2) l (map seq_elim l) /\
  list_biforall (fun e1 e2 : Exp => CIU_open Γ e1 e2) (map seq_elim l) l.
Proof.
  intros HCIU Hl. split.
  * apply List.Forall_map. eapply Forall_impl; [|exact Hl].
    intros e. apply closed_seq_elim.
  * apply biforall_map_both. rewrite List.Forall_forall in Hl. auto.
Qed.

Theorem seq_optim Γ (e : Exp) :
  EXP Γ ⊢ e ->
  CIU_open Γ e (seq_elim e) /\
  CIU_open Γ (seq_elim e) e. (* both are needed in the ind hyps. *)
Proof.
  revert Γ. induction e as [e IH] using size_exp_ind. intros Γ He.
  destruct e as [v | e].
  { split. all: apply CIU_iff_Rrel; auto. }
  pose proof CIU_IsPreCtxRel as CONG.
  destruct e; simpl.
  (* Except for sequences, both directions are proved by congruence. *)
  * (* EFun *)
    destruct_scopes.
    split; apply CONG; auto using closed_seq_elim; apply IH; solve [solve_size | assumption].
  * (* EValues *)
    destruct_scopes. apply indexed_to_forall in H2 as Hl.
    opose proof* (seq_optim_list Γ el) as (Hl' & Hto & Hfrom); [|exact Hl|].
    { intros e He. apply IH. solve_size. }
    split; by apply CONG.
  * (* ECons *)
    destruct_scopes.
    split; apply CONG; auto using closed_seq_elim; apply IH; solve [solve_size | assumption].
  * (* ETuple *)
    destruct_scopes. apply indexed_to_forall in H2 as Hl.
    opose proof* (seq_optim_list Γ l) as (Hl' & Hto & Hfrom); [|exact Hl|].
    { intros e He. apply IH. solve_size. }
    split; by apply CONG.
  * (* EMap *)
    apply closed_seq_elim in He as Hl'. simpl in Hl'.
    apply scoped_map_inv in Hl'. apply scoped_map_inv in He as Hl.
    rewrite List.Forall_forall in Hl.
    opose proof* (biforall_map_both
      (fun '(k, v) '(k', v') => CIU_open Γ (RExp k) (RExp k') /\ CIU_open Γ (RExp v) (RExp v'))
      (fun '(a, b) => (seq_elim a, seq_elim b)) l) as [Hto Hfrom].
    {
      intros [k v] Hin. destruct (Hl _ Hin) as [Hk Hv].
      split; split; apply IH; solve [solve_size | assumption].
    }
    rewrite <- List.Forall_forall in Hl.
    split; by apply CONG.
  * (* ECall *)
    destruct_scopes. apply indexed_to_forall in H4 as Hl.
    opose proof* (seq_optim_list Γ l) as (Hl' & Hto & Hfrom); [|exact Hl|].
    { intros e He. apply IH. solve_size. }
    split; apply CONG; auto using closed_seq_elim; apply IH; solve [solve_size | assumption].
  * (* EPrimOp *)
    destruct_scopes. apply indexed_to_forall in H2 as Hl.
    opose proof* (seq_optim_list Γ l) as (Hl' & Hto & Hfrom); [|exact Hl|].
    { intros e He. apply IH. solve_size. }
    split; by apply CONG.
  * (* EApp *)
    destruct_scopes. apply indexed_to_forall in H4 as Hl.
    opose proof* (seq_optim_list Γ l) as (Hl' & Hto & Hfrom); [|exact Hl|].
    { intros e' He'. apply IH. solve_size. }
    split; apply CONG; auto using closed_seq_elim; apply IH; solve [solve_size | assumption].
  * (* ECase *)
    apply closed_seq_elim in He as Hcl. simpl in Hcl.
    apply scoped_case_inv in Hcl as [He' Hl'].
    apply scoped_case_inv in He as [He Hl].
    rewrite List.Forall_forall in Hl.
    opose proof* (biforall_map_both
      (fun '(p, g, b) '(p', g', b') =>
        Forall (PatScoped Γ) p /\ p = p' /\
        CIU_open (PatListVars p + Γ) (RExp g) (RExp g') /\
        CIU_open (PatListVars p + Γ) (RExp b) (RExp b'))
      (fun '(p, g, b) => (p, seq_elim g, seq_elim b)) l) as [Hto Hfrom].
    {
      intros [[p g] b] Hin. destruct (Hl _ Hin) as (Hp & Hg & Hb).
      split; split_and!; try assumption; try reflexivity.
      all: apply IH; solve [solve_size | assumption].
    }
    rewrite <- List.Forall_forall in Hl.
    split; apply CONG; try assumption; apply IH; solve [solve_size | assumption].
  * (* ELet *)
    destruct_scopes.
    split; apply CONG; auto using closed_seq_elim; apply IH; solve [solve_size | assumption].
  * (* ESeq *)
    pose proof (closed_seq_elim _ _ He) as He'. simpl in He'.
    assert (EXP Γ ⊢ e1 /\ EXP Γ ⊢ e2) as [He1 He2] by (by destruct_scopes).
    pose proof (IH e1 ltac:(solve_size) Γ He1) as [CIUe1_to CIUe1_from].
    pose proof (IH e2 ltac:(solve_size) Γ He2) as [CIUe2_to CIUe2_from].
    (* the frame stack, in which `e1` is evaluated *)
    assert (forall ξ F, SUBSCOPE Γ ⊢ ξ ∷ 0 -> FSCLOSED F /\ Forall FrameWf F ->
      FSCLOSED (FSeq e2.[ξ] :: F) /\ Forall FrameWf (FSeq e2.[ξ] :: F)) as HFSeq. {
      intros ξ F Hξ [HF HFwf]. split; constructor; try assumption; constructor.
      by apply -> subst_preserves_scope_exp.
    }
    split; intros ξ Hξ; (split; [|split]).
    1-2, 4-5: apply -> subst_preserves_scope_red; [|exact Hξ]; by constructor.
    all: intros F HF [k Hterm]; simpl in *.
    all: specialize (HFSeq ξ F Hξ HF).
    all: destruct (CIUe1_to ξ Hξ) as [Hcl1 [Hcl1' Hto]], (CIUe1_from ξ Hξ) as [_ [_ Hfrom]].
    all: destruct (will_fail (seq_elim e1)) eqn:Hfail;
         [|destruct (is_safe_simple (seq_elim e1)) eqn:Hsafe].
    - (* to, the first expression fails *)
      inv Hterm. 2: inv_result.
      apply ex_intro in H3. apply Hto in H3 as [k1 Hterm]; [|assumption].
      apply term_eval_empty in Hterm as Heval.
      destruct Heval as (res & k2 & Hres & Heval & _).
      pose proof (will_fail_exception _ res (will_fail_subst _ ξ Hfail)
        (ex_intro _ k2 (conj Hres Heval))) as [exc ->].
      eapply term_step_term in Hterm; [|exact (frame_indep_nil _ _ _ _ Heval _)].
      inv Hterm. eexists.
      eapply step_term_term_plus; [exact (frame_indep_nil _ _ _ _ Heval _)|eassumption].
    - (* to, the first expression is safe *)
      inv Hterm. 2: inv_result.
      apply term_eval_empty in H3 as Heval.
      destruct Heval as (res & k1 & Hres & Heval & _).
      assert (exists v, ⟨[], (seq_elim e1).[ξ]⟩ -->* RValSeq [v]) as [v Hv]. {
        apply ex_intro, Hto in H3 as [k2 Hterm']; [|assumption].
        apply term_eval_empty in Hterm' as (res' & k3 & Hres' & Heval' & _).
        apply is_safe_simple_subst with (Γ := Γ) (ξ := ξ) in Hsafe;
          [|assumption|by apply closed_seq_elim].
        pose proof (is_safe_simple_no_effects _ res' Hsafe
          (ex_intro _ k3 (conj Hres' Heval'))) as [v ->].
        by exists v, k3.
      }
      assert (CIU res (RValSeq [v])) as HCIU. {
        eapply CIU_transitive_closed; [exact (proj2 (CIU_eval_base _ _ _ Hcl1 Heval))|].
        eapply CIU_transitive_closed; [exact (CIUe1_to ξ Hξ)|].
        exact (proj1 (CIU_eval _ _ Hcl1' Hv)).
      }
      eapply term_step_term in H3; [|exact (frame_indep_nil _ _ _ _ Heval _)].
      inv Hres. 1: by apply CIU_exc_not_valseq in HCIU.
      inv H3. apply (CIUe2_to ξ Hξ); [assumption|]. by eexists.
    - (* to, congruence *)
      assert (CIU_open Γ (° ESeq e1 e2) (° ESeq (seq_elim e1) (seq_elim e2))) as HCIU
        by (apply CONG; auto using closed_seq_elim).
      apply (HCIU ξ Hξ); [assumption|]. by eexists.
    - (* from, the first expression fails *)
      apply term_eval_empty in Hterm as Heval.
      destruct Heval as (res & k1 & Hres & Heval & _).
      pose proof (will_fail_exception _ res (will_fail_subst _ ξ Hfail)
        (ex_intro _ k1 (conj Hres Heval))) as [exc ->].
      apply ex_intro, Hfrom in Hterm as [k2 Hterm]; [|assumption].
      apply term_eval_empty in Hterm as Heval2.
      destruct Heval2 as (res2 & k3 & Hres2 & Heval2 & _).
      assert (CIU (RExc exc) res2) as HCIU. {
        eapply CIU_transitive_closed; [exact (proj2 (CIU_eval_base _ _ _ Hcl1' Heval))|].
        eapply CIU_transitive_closed; [exact (CIUe1_from ξ Hξ)|].
        exact (proj1 (CIU_eval_base _ _ _ Hcl1 Heval2)).
      }
      eapply term_step_term in Hterm; [|exact (frame_indep_nil _ _ _ _ Heval2 _)].
      inv Hres2. 2: by apply CIU_exc_not_valseq in HCIU.
      eexists. constructor.
      eapply step_term_term_plus; [exact (frame_indep_nil _ _ _ _ Heval2 _)|].
      constructor; [reflexivity|eassumption].
    - (* from, the first expression is safe *)
      apply ex_intro in Hterm. apply (CIUe2_from ξ Hξ) in Hterm as [k2 Hterm]; [|assumption].
      apply is_safe_simple_subst with (Γ := Γ) (ξ := ξ) in Hsafe;
        [|assumption|by apply closed_seq_elim].
      apply is_safe_simple_no_effects_core in Hsafe as [v [k3 [_ Heval]]].
      assert (⟨ FSeq e2.[ξ] :: F, (seq_elim e1).[ξ] ⟩ ↓) as Hterm'. {
        eexists. eapply step_term_term_plus; [exact (frame_indep_nil _ _ _ _ Heval _)|].
        constructor. eassumption.
      }
      apply Hfrom in Hterm' as [k4 Hterm']; [|assumption].
      eexists. constructor. eassumption.
    - (* from, congruence *)
      assert (CIU_open Γ (° ESeq (seq_elim e1) (seq_elim e2)) (° ESeq e1 e2)) as HCIU
        by (apply CONG; auto using closed_seq_elim).
      apply (HCIU ξ Hξ); [assumption|]. by eexists.
  * (* ELetRec *)
    apply closed_seq_elim in He as Hcl. simpl in Hcl.
    apply scoped_letrec_inv in Hcl as [Hl' He'].
    apply scoped_letrec_inv in He as [Hl He].
    rewrite List.Forall_forall in Hl.
    opose proof* (biforall_map_both
      (fun '(vl, b) '(vl', b') =>
        vl = vl' /\ CIU_open (length l + vl + Γ) (RExp b) (RExp b'))
      (fun '(n, e0) => (n, seq_elim e0)) l) as [Hto Hfrom].
    {
      intros [vl b] Hin. apply (Hl _) in Hin as Hb.
      split; (split; [reflexivity|]); apply IH; solve [solve_size | assumption].
    }
    rewrite <- List.Forall_forall in Hl.
    split; apply CONG; rewrite ?length_map in *; try assumption.
    all: apply IH; solve [solve_size | assumption].
  * (* ETry *)
    destruct_scopes.
    split; apply CONG; auto using closed_seq_elim; apply IH; solve [solve_size | assumption].
  * (* EBin *)
    destruct_scopes. apply indexed_to_forall in H2 as Hl.
    opose proof* (seq_optim_list Γ l) as (Hl' & Hto & Hfrom); [|exact Hl|].
    { intros e He. apply IH. solve_size. }
    split; by apply CONG.
  * (* ESeg *)
    destruct seg as [v s u t sg en]. destruct_scopes. simpl in *.
    split; apply CONG; simpl; auto using closed_seq_elim.
    all: apply IH; solve [solve_size | assumption].
Qed.
