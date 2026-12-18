From CoreErlang Require Export ScopingLemmas.
Import ListNotations.

(**
  This file defines `optimised_subst`, a more efficient variant of applying a list
  substitution (`e.[list_subst vs idsubst]`) to an expression, and proves that
  the two coincide if the substituted values are closed.

  In the semantics, a substitution is a function, which is shifted (`upn`) when
  it is pushed below binders, and shifting renames the substituted values.
  Instead, `optimised_subst` takes the list of substituted values directly, and only
  counts the number of binders passed so far (`k`). Since the substituted
  values are closed, they do not need to be renamed below binders.

  The semantics only substitutes closed values (if it starts from a closed
  configuration, see `sequential_step_func_closed` in `Equivalences.v`), thus
  the extracted interpreter uses `optimised_subst` instead of `subst`
  (see `HaskellExtraction.v`).
*)

(** * Definition *)

(** The result of `optimised_subst` for the name `n` below `k` binders: names bound
    below the substitution are kept, names referring to the substituted values
    are replaced, while the rest of the names are decreased by the number of
    substituted values (as `list_subst vs idsubst` does). *)
Definition optimised_subst_var (vs : list Val) (k n : nat) : Val + nat :=
  if n <? k
  then inr n
  else match nth_error vs (n - k) with
       | Some v => inl v
       | None => inr (n - length vs)
       end.

(** Substituting the values `vs` in an expression below `k` binders *)
Fixpoint optimised_subst (vs : list Val) (k : nat) (base : Exp) : Exp :=
match base with
  | VVal v => VVal (optimised_substVal vs k v)
  | EExp e => EExp (optimised_substNonVal vs k e)
end
with optimised_substVal (vs : list Val) (k : nat) (ex : Val) : Val :=
match ex with
 | VNil         => ex
 | VLit l       => ex
 | VPid p       => ex
 | VCons hd tl  => VCons (optimised_substVal vs k hd) (optimised_substVal vs k tl)
 | VTuple l     => VTuple (map (optimised_substVal vs k) l)
 | VMap l       => VMap (map (prod_map (optimised_substVal vs k) (optimised_substVal vs k)) l)
 | VVar n       => match optimised_subst_var vs k n with
                     | inl v => v
                     | inr num => VVar num
                     end
 | VFunId (n,a) => match optimised_subst_var vs k n with
                     | inl v => v
                     | inr num => VFunId (num, a)
                     end
 | VClos ext id vl e  =>
   VClos (map (fun '(i,ls,x) => (i,ls, optimised_subst vs (length ext + ls + k) x)) ext) id vl (optimised_subst vs (length ext + vl + k) e)
 | VBitstring b => ex
end
with optimised_substNonVal (vs : list Val) (k : nat) (ex : NonVal) : NonVal :=
match ex with
 | EFun vl e        => EFun vl (optimised_subst vs (vl + k) e)
 | EValues el       => EValues (map (optimised_subst vs k) el)
 | ECons   hd tl    => ECons (optimised_subst vs k hd) (optimised_subst vs k tl)
 | ETuple  l        => ETuple (map (optimised_subst vs k) l)
 | EMap    l        => EMap (map (prod_map (optimised_subst vs k) (optimised_subst vs k)) l)
 | ECall   m f l    => ECall (optimised_subst vs k m) (optimised_subst vs k f) (map (optimised_subst vs k) l)
 | EPrimOp f l      => EPrimOp f (map (optimised_subst vs k) l)
 | EApp    e l      => EApp (optimised_subst vs k e) (map (optimised_subst vs k) l)
 | ECase   e l      => ECase (optimised_subst vs k e) (map (fun '(p,x,y) => (map (optimised_substPat vs k) p,
                                                                optimised_subst vs (PatListVars p + k) x,
                                                                optimised_subst vs (PatListVars p + k) y)) l)
 | ELet    l e1 e2  => ELet l (optimised_subst vs k e1) (optimised_subst vs (l + k) e2)
 | ESeq    e1 e2    => ESeq (optimised_subst vs k e1) (optimised_subst vs k e2)
 | ELetRec l e      => ELetRec (map (fun '(n,x) => (n, optimised_subst vs (length l + n + k) x)) l) (optimised_subst vs (length l + k) e)
 | ETry    e1 vl1 e2 vl2 e3 => ETry (optimised_subst vs k e1) vl1 (optimised_subst vs (vl1 + k) e2) vl2 (optimised_subst vs (vl2 + k) e3)
 | EBin l                => EBin (map (optimised_subst vs k) l)
 | ESeg (Build_Segment val size u t s e) => ESeg (Build_Segment (optimised_subst vs k val) (optimised_subst vs k size) u t s e)
end
(** The sizes of the segments of binary patterns are scoped outside of the
    pattern, thus they are substituted below the same number of binders as
    the pattern. *)
with optimised_substPat (vs : list Val) (k : nat) (p : Pat) : Pat :=
match p with
 | PVar => p
 | PLit l => p
 | PCons hd tl => PCons (optimised_substPat vs k hd) (optimised_substPat vs k tl)
 | PTuple l => PTuple (map (optimised_substPat vs k) l)
 | PMap l => PMap (map (prod_map (optimised_substPat vs k) (optimised_substPat vs k)) l)
 | PNil => p
 | PBin segments => PBin (map (fun seg =>
                                match seg with
                                | Build_Segment val size u t s e =>
                                  Build_Segment (optimised_substPat vs k val) (optimised_substVal vs k size) u t s e
                                end
                              )
                          segments)
end.

(** * Correctness *)

(** Shifting a substitution `a` times after shifting it `b` times *)
Lemma upn_upn : forall a b ξ, upn a (upn b ξ) = upn (a + b) ξ.
Proof.
  induction a; intros; simpl; [reflexivity|]. by rewrite IHa.
Qed.

(** A shifted list substitution of closed values behaves as `optimised_subst_var` *)
Lemma optimised_subst_var_correct (vs : list Val) :
  Forall (fun v => VALCLOSED v) vs ->
  forall k n, upn k (list_subst vs idsubst) n = optimised_subst_var vs k n.
Proof.
  intros Hvs k. induction k; intros n; unfold optimised_subst_var.
  * simpl. rewrite Nat.sub_0_r. destruct (nth_error vs n) eqn:Hn.
    - assert (n < length vs) as Hlt by (apply nth_error_Some; congruence).
      rewrite list_subst_lt by assumption.
      apply nth_error_nth with (d := VNil) in Hn. by rewrite Hn.
    - apply nth_error_None in Hn.
      by rewrite list_subst_ge.
  * destruct n; simpl; [reflexivity|].
    unfold shift. rewrite IHk. unfold optimised_subst_var.
    destruct (n <? k) eqn:Hnk; simpl.
    - apply Nat.ltb_lt in Hnk.
      replace (S n <? S k) with true by (symmetry; apply Nat.ltb_lt; lia).
      reflexivity.
    - apply Nat.ltb_ge in Hnk.
      replace (S n <? S k) with false by (symmetry; apply Nat.ltb_ge; lia).
      destruct (nth_error vs (n - k)) eqn:Hn.
      + f_equal. apply closed_ignores_ren_val.
        apply nth_error_In in Hn. rewrite Forall_forall in Hvs. by apply Hvs.
      + apply nth_error_None in Hn. f_equal. lia.
Qed.

(** `optimised_subst` coincides with the application of a (shifted) list substitution
    of closed values *)
Theorem optimised_subst_correct (vs : list Val) :
  Forall (fun v => VALCLOSED v) vs ->
     (forall e k, optimised_subst vs k e = e.[upn k (list_subst vs idsubst)])
  /\ (forall e k, optimised_substNonVal vs k e = e.[upn k (list_subst vs idsubst)]ₑ)
  /\ (forall e k, optimised_substVal vs k e = e.[upn k (list_subst vs idsubst)]ᵥ)
  /\ (forall p k, optimised_substPat vs k p = p.[upn k (list_subst vs idsubst)]ₚ).
Proof.
  intros Hvs.
  remember (list_subst vs idsubst) as ξ.
  eapply Exp_ind with
    (Q := Forall (fun e => forall k, optimised_subst vs k e = e.[upn k ξ]))
    (QV := Forall (fun e => forall k, optimised_substVal vs k e = e.[upn k ξ]ᵥ))
    (R := Forall (PBoth (fun e => forall k, optimised_subst vs k e = e.[upn k ξ])))
    (RV := Forall (PBoth (fun e => forall k, optimised_substVal vs k e = e.[upn k ξ]ᵥ)))
    (VV := Forall (fun x => forall k, optimised_subst vs k x.2 = x.2.[upn k ξ]))
    (W := Forall (fun x =>
             Forall (fun p => forall k, optimised_substPat vs k p = p.[upn k ξ]ₚ) x.1.1
          /\ (forall k, optimised_subst vs k x.1.2 = x.1.2.[upn k ξ])
          /\ (forall k, optimised_subst vs k x.2 = x.2.[upn k ξ])))
    (Z := Forall (fun x => forall k, optimised_subst vs k x.2 = x.2.[upn k ξ]))
    (PQ := Forall (fun p => forall k, optimised_substPat vs k p = p.[upn k ξ]ₚ))
    (PR := Forall (PBoth (fun p => forall k, optimised_substPat vs k p = p.[upn k ξ]ₚ)))
    (PT := Forall (fun seg =>
             (forall k, optimised_substPat vs k (seg_val seg) = (seg_val seg).[upn k ξ]ₚ)
          /\ (forall k, optimised_substVal vs k (seg_size seg) = (seg_size seg).[upn k ξ]ᵥ)));
  intros.
  (* Exp *)
  * simpl. by rewrite H.
  * simpl. by rewrite H.
  (* Val *)
  * reflexivity.
  * reflexivity.
  * reflexivity.
  * simpl. by rewrite H, H0.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros x Hx. apply Hx.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros [x y] [Hx Hy]. simpl in *.
    by rewrite Hx, Hy.
  * simpl. subst ξ. by rewrite optimised_subst_var_correct.
  * destruct n as [n a]. simpl. subst ξ. by rewrite optimised_subst_var_correct.
  * simpl. rewrite upn_upn, H0. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros [[i ls] x] Hx. simpl in *.
    by rewrite upn_upn, Hx.
  * reflexivity.
  (* NonVal *)
  * simpl. by rewrite upn_upn, H.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros x Hx. apply Hx.
  * simpl. by rewrite H, H0.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros x Hx. apply Hx.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros [x y] [Hx Hy]. simpl in *.
    by rewrite Hx, Hy.
  * simpl. rewrite H, H0. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H1]. intros x Hx. apply Hx.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros x Hx. apply Hx.
  * simpl. rewrite H. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H0]. intros x Hx. apply Hx.
  * simpl. rewrite H. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H0]. intros [[p x] y] [Hp [Hx Hy]]. simpl in *.
    rewrite !upn_upn, Hx, Hy. f_equal. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact Hp]. intros q Hq. apply Hq.
  * simpl. by rewrite upn_upn, H, H0.
  * simpl. by rewrite H, H0.
  * simpl. rewrite upn_upn, H. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H0]. intros [n x] Hx. simpl in *.
    by rewrite upn_upn, Hx.
  * simpl. by rewrite !upn_upn, H, H0, H1.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros x Hx. apply Hx.
  * destruct seg. simpl in *. by rewrite H, H0.
  (* Pattern *)
  * reflexivity.
  * reflexivity.
  * reflexivity.
  * simpl. by rewrite H, H0.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros x Hx. apply Hx.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros [x y] [Hx Hy]. simpl in *.
    by rewrite Hx, Hy.
  * simpl. f_equal. apply map_ext_Forall.
    eapply Forall_impl; [|exact H]. intros [] [Hv Hs]. simpl in *.
    by rewrite Hv, Hs.
  (* List *)
  * by constructor.
  * by constructor.
  * by constructor.
  * by constructor.
  * by constructor.
  * constructor; [split|]; assumption.
  * by constructor.
  * constructor; [split|]; assumption.
  * by constructor.
  * by constructor.
  * by constructor.
  * constructor; [split; [|split]|]; assumption.
  * by constructor.
  * by constructor.
  * by constructor.
  * by constructor.
  * by constructor.
  * constructor; [split|]; assumption.
  * by constructor.
  * constructor; [split|]; assumption.
Qed.

(** The special case used by the semantics: substituting closed values in an
    expression *)
Corollary optimised_subst_list_subst (vs : list Val) (e : Exp) :
  Forall (fun v => VALCLOSED v) vs ->
  optimised_subst vs 0 e = e.[list_subst vs idsubst].
Proof.
  intros Hvs. by apply (optimised_subst_correct vs Hvs) with (k := 0).
Qed.
