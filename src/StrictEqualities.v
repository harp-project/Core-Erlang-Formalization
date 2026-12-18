(**
  This file defines strict (i.e., syntactic) boolean equality for the syntax
  of Core Erlang, and proves that it coincides with definitional equality.

  Unlike the value equality `Val_eqb` of `Equalities.v` (which simulates
  Erlang's term equality, and is weakened: all PIDs are considered equal, and
  closures are compared based on their reference number), this equality
  compares every component of the syntax. It is a boolean function (instead
  of the decision procedure `Exp_eq_dec`), so that it can be used in the
  extracted interpreter.
*)

From CoreErlang Require Export Equalities.

Import ListNotations.

(** Strict boolean equality of expressions, non-value expressions, values
    and patterns. *)
Fixpoint Exp_eqb_strict (e1 e2 : Exp) : bool :=
  match e1, e2 with
  | VVal a, VVal a' => Val_eqb_strict a a'
  | EExp e1, EExp e2 => NonVal_eqb_strict e1 e2
  | _, _ => false
  end
with NonVal_eqb_strict (e1 e2 : NonVal) : bool :=
  match e1, e2 with
  | EValues l, EValues l' => list_eqb Exp_eqb_strict l l'
  | EFun vl e, EFun vl' e' => Nat.eqb vl vl' && Exp_eqb_strict e e'
  | ECons hd tl, ECons hd' tl' => Exp_eqb_strict hd hd' && Exp_eqb_strict tl tl'
  | ETuple l, ETuple l' => list_eqb Exp_eqb_strict l l'
  | ECall m f l, ECall m' f' l' => Exp_eqb_strict f f' && Exp_eqb_strict m m' &&
      list_eqb Exp_eqb_strict l l'
  | EPrimOp f l, EPrimOp f' l' => String.eqb f f' && list_eqb Exp_eqb_strict l l'
  | EApp exp l, EApp exp' l' => Exp_eqb_strict exp exp' && list_eqb Exp_eqb_strict l l'
  | ECase e l, ECase e' l' => Exp_eqb_strict e e'
      && list_eqb (prod_eqb (prod_eqb (list_eqb Pat_eqb_strict) Exp_eqb_strict) Exp_eqb_strict) l l'
  | ELet l e1 e2, ELet l' e1' e2' => 
      Nat.eqb l l' && Exp_eqb_strict e1 e1' && Exp_eqb_strict e2 e2'
  | ESeq e1 e2, ESeq e1' e2' => andb (Exp_eqb_strict e1 e1') (Exp_eqb_strict e2 e2')
  | ELetRec l e, ELetRec l' e' => list_eqb (prod_eqb Nat.eqb Exp_eqb_strict) l l' && Exp_eqb_strict e e'
  | EMap l, EMap l' => list_eqb (prod_eqb Exp_eqb_strict Exp_eqb_strict) l l'
  | ETry e1 vl1 e2 vl2 e3, ETry e1' vl1' e2' vl2' e3' => 
      Nat.eqb vl1 vl1' && Nat.eqb vl2 vl2' &&
      Exp_eqb_strict e1 e1' && Exp_eqb_strict e2 e2' && Exp_eqb_strict e3 e3'
  | EBin l, EBin l'     => list_eqb Exp_eqb_strict l l'
  | ESeg seg, ESeg seg' => Segment_eqb Exp_eqb_strict Exp_eqb_strict seg seg'
  | _, _ => false
  end
with Val_eqb_strict (v1 v2 : Val) : bool :=
  match v1, v2 with
  | VNil, VNil => true
  | VLit l, VLit l' => Lit_beq l l'
  | VPid p, VPid p' => Nat.eqb p p'
  | VCons hd tl, VCons hd' tl' => Val_eqb_strict hd hd' && Val_eqb_strict tl tl'
  | VTuple l, VTuple l' => list_eqb Val_eqb_strict l l'
  | VMap l, VMap l' => list_eqb (prod_eqb Val_eqb_strict Val_eqb_strict) l l'
  | VVar v, VVar v' => Nat.eqb v v'
  | VFunId v, VFunId v' => funid_eqb v v'
  | VClos ext id vc e, VClos ext' id' vc' e' => 
      Nat.eqb id id' && Nat.eqb vc vc' && Exp_eqb_strict e e' &&
      list_eqb (prod_eqb (prod_eqb Nat.eqb Nat.eqb) Exp_eqb_strict) ext ext'
  | VBitstring bits, VBitstring bits' => bvn_eqb bits bits'
  | _, _ => false
  end
with Pat_eqb_strict (p1 p2 : Pat) : bool :=
match p1, p2 with
| PVar, PVar => true
| PLit l, PLit l' => Lit_beq l l'
| PCons hd tl, PCons hd' tl' => Pat_eqb_strict hd hd' && Pat_eqb_strict tl tl'
| PTuple l, PTuple l' => list_eqb Pat_eqb_strict l l'
| PMap l, PMap l' => list_eqb (prod_eqb Pat_eqb_strict Pat_eqb_strict) l l'
| PNil, PNil => true
| PBin segs, PBin segs' => list_eqb (Segment_eqb Pat_eqb_strict Val_eqb_strict) segs segs'
| _, _ => false
end.

(** Reflexivity of strict equality (with its projections below). *)
Theorem Private_eqb_strict_refl :
     (forall e, Exp_eqb_strict e e = true)
  /\ (forall e, NonVal_eqb_strict e e = true)
  /\ (forall v, Val_eqb_strict v v = true)
  /\ (forall p, Pat_eqb_strict p p = true).
Proof.
  apply Exp_ind with
    (Q := Forall (fun v => Exp_eqb_strict v v = true))
    (QV := Forall (fun v => Val_eqb_strict v v = true))
    (R  := Forall (PBoth (fun e => Exp_eqb_strict e e = true)))
    (RV := Forall (PBoth (fun v => Val_eqb_strict v v = true)))
    (VV := Forall (fun '(_,_,e) => Exp_eqb_strict e e = true))
    (W  := Forall (fun '(lp,e1,e2) => Forall (fun p => Pat_eqb_strict p p = true) lp
                    /\ Exp_eqb_strict e1 e1 = true /\ Exp_eqb_strict e2 e2 = true))
    (Z  := Forall (fun '(_,e) => Exp_eqb_strict e e = true))
    (PQ := Forall (fun p => Pat_eqb_strict p p = true))
    (PR := Forall (PBoth (fun p => Pat_eqb_strict p p = true)))
    (PT := Forall (fun seg : Segment Pat Val => Pat_eqb_strict (seg_val seg) (seg_val seg) = true
                    /\ Val_eqb_strict (seg_size seg) (seg_size seg) = true))
  ; simpl; auto.
  (* Val *)
  * apply Lit_eqb_refl.
  * apply Nat.eqb_refl.
  * intros hd IHhd tl IHtl. rewrite IHhd, IHtl. reflexivity.
  * intros l IHl. now apply list_eqb_refl_Forall.
  * intros l IHl. induction IHl as [|[v1 v2] l [Hv1 Hv2] HF IH]; auto. simpl in *.
    rewrite Hv1, Hv2, IH. reflexivity.
  * apply Nat.eqb_refl.
  * intros [n a]. simpl. now rewrite !Nat.eqb_refl.
  * intros ext IHext id vl e IHe. rewrite IHe, Nat.eqb_refl, Nat.eqb_refl. simpl.
    clear -IHext. induction IHext as [|[[i ls] e] ext He HF IH]; auto.
    simpl in He. simpl. rewrite IH, He, Nat.eqb_refl, Nat.eqb_refl. reflexivity.
  * apply bvn_eqb_refl.
  (* NonVal *)
  * intros vl e IHe. rewrite IHe, Nat.eqb_refl. reflexivity.
  * intros el IHel. now apply list_eqb_refl_Forall.
  * intros hd IHhd tl IHtl. rewrite IHhd, IHtl. reflexivity.
  * intros l IHl. now apply list_eqb_refl_Forall.
  * intros l IHl. induction IHl as [|[e1 e2] l [He1 He2] HF IH]; auto. simpl in *.
    rewrite He1, He2, IH. reflexivity.
  * intros m f l IHm IHf IHl. rewrite IHm, IHf. simpl. now apply list_eqb_refl_Forall.
  * intros f l IHl. rewrite String.eqb_refl. simpl. now apply list_eqb_refl_Forall.
  * intros e IHe l IHl. rewrite IHe. simpl. now apply list_eqb_refl_Forall.
  * intros e IHe l IHl. rewrite IHe. simpl.
    induction IHl as [|[[lp e1] e2] l [Hlp [He1 He2]] HF IH]; auto.
    assert (Hlpres : list_eqb Pat_eqb_strict lp lp = true) by now apply list_eqb_refl_Forall.
    simpl. rewrite Hlpres, He1, He2, IH. reflexivity.
  * intros l e1 IHe1 e2 IHe2. rewrite IHe1, IHe2, Nat.eqb_refl. reflexivity.
  * intros e1 IHe1 e2 IHe2. rewrite IHe1, IHe2. reflexivity.
  * intros l e IHe IHl.
    assert (Hlres : list_eqb (prod_eqb Nat.eqb Exp_eqb_strict) l l = true).
    { clear -IHl. induction IHl as [|[n e] l He HF IH]; auto. simpl in He. simpl.
      rewrite Nat.eqb_refl, He, IH. reflexivity. }
    rewrite Hlres, IHe. reflexivity.
  * intros e1 IHe1 vl1 e2 IHe2 vl2 e3 IHe3.
    rewrite Nat.eqb_refl, Nat.eqb_refl, IHe1, IHe2, IHe3. reflexivity.
  * intros l IHl. now apply list_eqb_refl_Forall.
  * intros seg IHval IHsize.
    destruct seg; simpl in *;
      rewrite IHval, IHsize, Nat.eqb_refl, BinSign_eqb_refl, BinType_eqb_refl, BinEnd_eqb_refl.
    reflexivity.
  (* Pattern *)
  * apply Lit_eqb_refl.
  * intros hd IHhd tl IHtl. rewrite IHhd, IHtl. reflexivity.
  * intros l IHl. now apply list_eqb_refl_Forall.
  * intros l IHl. induction IHl as [|[p1 p2] l [Hp1 Hp2] HF IH]; auto. simpl in *.
    rewrite Hp1, Hp2, IH. reflexivity.
  * intros l IHl. induction IHl as [|s l [Hv Hs] HF IH]; auto. simpl.
    destruct s; simpl in *; rewrite Hv, Hs, Nat.eqb_refl, BinSign_eqb_refl, BinType_eqb_refl, BinEnd_eqb_refl, IH.
    reflexivity.
Qed.

Corollary eqb_strict_refl : forall e, Exp_eqb_strict e e = true.
Proof. now apply Private_eqb_strict_refl. Qed.

Corollary eqb_strict_refl_nonval : forall e, NonVal_eqb_strict e e = true.
Proof. now apply Private_eqb_strict_refl. Qed.

Corollary eqb_strict_refl_val : forall v, Val_eqb_strict v v = true.
Proof. now apply Private_eqb_strict_refl. Qed.

Corollary eqb_strict_refl_pat : forall p, Pat_eqb_strict p p = true.
Proof. now apply Private_eqb_strict_refl. Qed.

(** Strict equality implies definitional equality. *)
Lemma Private_eqb_strict_eq_fwd :
     (forall e1 e2, Exp_eqb_strict e1 e2 = true -> e1 = e2)
  /\ (forall e1 e2, NonVal_eqb_strict e1 e2 = true -> e1 = e2)
  /\ (forall v1 v2, Val_eqb_strict v1 v2 = true -> v1 = v2)
  /\ (forall p1 p2, Pat_eqb_strict p1 p2 = true -> p1 = p2).
Proof.
  apply Exp_ind with
    (Q  := Forall (fun e1 => forall e2, Exp_eqb_strict e1 e2 = true -> e1 = e2))
    (QV := Forall (fun v1 => forall v2, Val_eqb_strict v1 v2 = true -> v1 = v2))
    (R  := Forall (PBoth (fun e1 => forall e2, Exp_eqb_strict e1 e2 = true -> e1 = e2)))
    (RV := Forall (PBoth (fun v1 => forall v2, Val_eqb_strict v1 v2 = true -> v1 = v2)))
    (VV := Forall (fun '(_,_,e1) => forall e2, Exp_eqb_strict e1 e2 = true -> e1 = e2))
    (W  := Forall (fun '(lp,e1,e1') =>
             Forall (fun p1 => forall p2, Pat_eqb_strict p1 p2 = true -> p1 = p2) lp
             /\ (forall e2, Exp_eqb_strict e1 e2 = true -> e1 = e2)
             /\ (forall e2, Exp_eqb_strict e1' e2 = true -> e1' = e2)))
    (Z  := Forall (fun '(_,e1) => forall e2, Exp_eqb_strict e1 e2 = true -> e1 = e2))
    (PQ := Forall (fun p1 => forall p2, Pat_eqb_strict p1 p2 = true -> p1 = p2))
    (PR := Forall (PBoth (fun p1 => forall p2, Pat_eqb_strict p1 p2 = true -> p1 = p2)))
    (PT := Forall (fun seg : Segment Pat Val =>
             (forall p2, Pat_eqb_strict (seg_val seg) p2 = true -> seg_val seg = p2)
             /\ (forall v2, Val_eqb_strict (seg_size seg) v2 = true -> seg_size seg = v2)))
  ; simpl; auto.
  (* Exp/NonVal wrappers *)
  * intros v IHv e2 Heq. destruct e2; try discriminate. apply IHv in Heq. subst. reflexivity.
  * intros e IHe e2 Heq. destruct e2; try discriminate. apply IHe in Heq. subst. reflexivity.
  (* Val *)
  * intros v2 Heq. destruct v2; try discriminate. reflexivity.
  * intros l v2 Heq. destruct v2; try discriminate. apply Lit_eqb_eq in Heq. subst. reflexivity.
  * intros p v2 Heq. destruct v2; try discriminate. apply Nat.eqb_eq in Heq. subst. reflexivity.
  * intros hd IHhd tl IHtl v2 Heq. destruct v2; try discriminate.
    apply andb_prop in Heq as [Hhd Htl].
    apply IHhd in Hhd. apply IHtl in Htl. subst. reflexivity.
  * intros l IHl v2 Heq. destruct v2; try discriminate.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros l IHl v2 Heq. destruct v2 as [| | | | | l' | | | |]; try discriminate.
    assert (l = l') as Hleq.
    { revert l' Heq. induction IHl as [|[v1 v2] l [Hv1 Hv2] HF IH]; intros [|[v1' v2'] l'] Heq;
        try discriminate.
      - reflexivity.
      - simpl in Heq, Hv1, Hv2. apply andb_prop in Heq as [Hhd Htl].
        apply andb_prop in Hhd as [Hkey Hval].
        apply Hv1 in Hkey. apply Hv2 in Hval. apply IH in Htl.
        subst. reflexivity. }
    subst. reflexivity.
  * intros n v2 Heq. destruct v2; try discriminate. apply Nat.eqb_eq in Heq. subst. reflexivity.
  * intros [n a] v2 Heq. destruct v2 as [| | | | | | | [n' a'] | |]; try discriminate.
    unfold funid_eqb in Heq.
    apply andb_prop in Heq as [Hn Ha]. apply Nat.eqb_eq in Hn, Ha. subst. reflexivity.
  * intros ext IHext id vl e IHe v2 Heq. destruct v2 as [| | | | | | | | ext' id' vl' e' |];
      try discriminate.
    apply andb_prop in Heq as [Heq Hext]. apply andb_prop in Heq as [Heq He].
    apply andb_prop in Heq as [Hid Hvl]. apply Nat.eqb_eq in Hid, Hvl.
    apply IHe in He. subst id vl e.
    assert (ext = ext') as Hexteq.
    { revert ext' Hext. induction IHext as [|[[i ls] x] ext Hx HF IH];
        intros [|[[i' ls'] x'] ext'] Heq; try discriminate.
      - reflexivity.
      - simpl in Heq, Hx. apply andb_prop in Heq as [Hhd Htl].
        apply andb_prop in Hhd as [Hils Hx']. apply andb_prop in Hils as [Hi Hls].
        apply Nat.eqb_eq in Hi, Hls.
        apply Hx in Hx'. apply IH in Htl.
        subst. reflexivity. }
    subst. reflexivity.
  * intros b v2 Heq. destruct v2; try discriminate. apply bvn_eqb_eq in Heq. by subst.
  (* NonVal *)
  * intros vl e IHe e2 Heq. destruct e2; try discriminate. apply andb_prop in Heq as [Hvl He].
    apply Nat.eqb_eq in Hvl. apply IHe in He. subst. reflexivity.
  * intros el IHel e2 Heq. destruct e2; try discriminate.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros hd IHhd tl IHtl e2 Heq. destruct e2; try discriminate.
    apply andb_prop in Heq as [Hhd Htl].
    apply IHhd in Hhd. apply IHtl in Htl. subst. reflexivity.
  * intros l IHl e2 Heq. destruct e2; try discriminate.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros l IHl e2 Heq. destruct e2 as [| | | | l' | | | | | | | | | |]; try discriminate.
    assert (l = l') as Hleq.
    { revert l' Heq. induction IHl as [|[e1 e2] l [He1 He2] HF IH]; intros [|[e1' e2'] l'] Heq;
        try discriminate.
      - reflexivity.
      - simpl in Heq, He1, He2. apply andb_prop in Heq as [Hhd Htl].
        apply andb_prop in Hhd as [Hkey Hval].
        apply He1 in Hkey. apply He2 in Hval. apply IH in Htl.
        subst. reflexivity. }
    subst. reflexivity.
  * intros m f l IHm IHf IHl e2 Heq. destruct e2; try discriminate.
    apply andb_prop in Heq as [Heq Hl]. apply andb_prop in Heq as [Hf Hm].
    apply IHf in Hf. apply IHm in Hm. subst f m.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros f l IHl e2 Heq. destruct e2 as [| | | | | | f' l' | | | | | | | |]; try discriminate.
    apply andb_prop in Heq as [Hf Hl].
    apply String.eqb_eq in Hf. subst f'.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros e IHe l IHl e2 Heq. destruct e2; try discriminate. apply andb_prop in Heq as [He Hl].
    apply IHe in He. subst e.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros e IHe l IHl e2 Heq. destruct e2 as [| | | | | | | | e' l' | | | | | |]; try discriminate.
    apply andb_prop in Heq as [He Hl].
    apply IHe in He. subst e.
    assert (l = l') as Hleq.
    { clear -IHl Hl. revert l' Hl.
      induction IHl as [|[[lp e1] e1'] l [Hlp [He1 He1']] HF IH];
        intros [|[[lp' ea] eb] l'] Heq; try discriminate.
      - reflexivity.
      - simpl in Heq. apply andb_prop in Heq as [Hhd Htl].
        apply andb_prop in Hhd as [Hhd Heb]. apply andb_prop in Hhd as [Hlp' Hea].
        apply He1 in Hea. apply He1' in Heb. apply IH in Htl.
        assert (lp = lp') as Hlpeq by (eapply list_eqb_eq_Forall; eassumption).
        subst. reflexivity. }
    subst. reflexivity.
  * intros l e1 IHe1 e2 IHe2 e' Heq. destruct e'; try discriminate.
    apply andb_prop in Heq as [Heq He2]. apply andb_prop in Heq as [Hl He1].
    apply Nat.eqb_eq in Hl. apply IHe1 in He1. apply IHe2 in He2. subst. reflexivity.
  * intros e1 IHe1 e2 IHe2 e' Heq. destruct e'; try discriminate.
    apply andb_prop in Heq as [He1 He2].
    apply IHe1 in He1. apply IHe2 in He2. subst. reflexivity.
  * intros l e IHe IHl e2 Heq. destruct e2 as [| | | | | | | | | | | l' e' | | |];
      try discriminate.
    apply andb_prop in Heq as [Hl He].
    apply IHe in He. subst e.
    assert (l = l') as Hleq.
    { clear -IHl Hl. revert l' Hl. induction IHl as [|[n x] l Hx HF IH];
        intros [|[n' x'] l'] Heq; try discriminate.
      - reflexivity.
      - simpl in Heq, Hx. apply andb_prop in Heq as [Hhd Htl].
        apply andb_prop in Hhd as [Hn Hx']. apply Nat.eqb_eq in Hn.
        apply Hx in Hx'. apply IH in Htl.
        subst. reflexivity. }
    subst. reflexivity.
  * intros e1 IHe1 vl1 e2 IHe2 vl2 e3 IHe3 e' Heq. destruct e'; try discriminate.
    apply andb_prop in Heq as [Heq He3]. apply andb_prop in Heq as [Heq He2].
    apply andb_prop in Heq as [Heq He1]. apply andb_prop in Heq as [Hvl1 Hvl2].
    apply Nat.eqb_eq in Hvl1, Hvl2. apply IHe1 in He1. apply IHe2 in He2. apply IHe3 in He3.
    subst. reflexivity.
  * intros l IHl e2 Heq. destruct e2; try discriminate.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros seg IHval IHsize e2 Heq.
    destruct e2 as [| | | | | | | | | | | | | | seg']; try discriminate.
    destruct seg, seg'. simpl in *.
    apply andb_prop in Heq as [Heq Hend]. apply andb_prop in Heq as [Heq Hsign].
    apply andb_prop in Heq as [Heq Htype]. apply andb_prop in Heq as [Heq Hunit].
    apply andb_prop in Heq as [Hval Hsize].
    apply IHval in Hval. apply IHsize in Hsize. apply Nat.eqb_eq in Hunit.
    apply BinType_eqb_eq in Htype. apply BinSign_eqb_eq in Hsign. apply BinEnd_eqb_eq in Hend.
    subst. reflexivity.
  (* Pattern *)
  * intros p2 Heq. destruct p2; try discriminate. reflexivity.
  * intros l p2 Heq. destruct p2; try discriminate. apply Lit_eqb_eq in Heq. subst. reflexivity.
  * intros p2 Heq. destruct p2; try discriminate. reflexivity.
  * intros hd IHhd tl IHtl p2 Heq. destruct p2; try discriminate.
    apply andb_prop in Heq as [Hhd Htl].
    apply IHhd in Hhd. apply IHtl in Htl. subst. reflexivity.
  * intros l IHl p2 Heq. destruct p2; try discriminate.
    f_equal. eapply list_eqb_eq_Forall; eassumption.
  * intros l IHl p2 Heq. destruct p2 as [| | | | l' | |]; try discriminate.
    assert (l = l') as Hleq.
    { clear -IHl Heq. revert l' Heq. induction IHl as [|[p1 p2] l [Hp1 Hp2] HF IH];
        intros [|[p1' p2'] l'] Heq; try discriminate.
      - reflexivity.
      - simpl in Heq, Hp1, Hp2. apply andb_prop in Heq as [Hhd Htl].
        apply andb_prop in Hhd as [Hkey Hval].
        apply Hp1 in Hkey. apply Hp2 in Hval. apply IH in Htl.
        subst. reflexivity. }
    subst. reflexivity.
  * intros l IHl p2 Heq. destruct p2 as [| | | | | | l']; try discriminate.
    assert (l = l') as Hleq.
    { clear -IHl Heq. revert l' Heq.
      induction IHl as [|s l [Hv Hs] HF IH]; intros [|s' l'] Heq; try discriminate.
      - reflexivity.
      - destruct s, s'. simpl in *.
        apply andb_prop in Heq as [Hhd Htl].
        apply andb_prop in Hhd as [Hhd Hend]. apply andb_prop in Hhd as [Hhd Hsign].
        apply andb_prop in Hhd as [Hhd Htype]. apply andb_prop in Hhd as [Hhd Hunit].
        apply andb_prop in Hhd as [Hval Hsize].
        apply Hv in Hval. apply Hs in Hsize. apply Nat.eqb_eq in Hunit.
        apply BinType_eqb_eq in Htype. apply BinSign_eqb_eq in Hsign. apply BinEnd_eqb_eq in Hend.
        apply IH in Htl.
        subst. reflexivity. }
    subst. reflexivity.
Qed.

(** Strict equality coincides with definitional equality (with its
    projections below). *)
Theorem Private_eqb_strict_eq :
     (forall e1 e2, Exp_eqb_strict e1 e2 = true <-> e1 = e2)
  /\ (forall e1 e2, NonVal_eqb_strict e1 e2 = true <-> e1 = e2)
  /\ (forall v1 v2, Val_eqb_strict v1 v2 = true <-> v1 = v2)
  /\ (forall p1 p2, Pat_eqb_strict p1 p2 = true <-> p1 = p2).
Proof.
  destruct Private_eqb_strict_eq_fwd as [F1 [F2 [F3 F4]]].
  destruct Private_eqb_strict_refl as [R1 [R2 [R3 R4]]].
  split; [| split; [| split]].
  - intros e1 e2. split. apply F1. intros; subst; apply R1.
  - intros e1 e2. split. apply F2. intros; subst; apply R2.
  - intros v1 v2. split. apply F3. intros; subst; apply R3.
  - intros p1 p2. split. apply F4. intros; subst; apply R4.
Qed.

Corollary eqb_strict_eq : forall e1 e2, Exp_eqb_strict e1 e2 = true <-> e1 = e2.
Proof. apply Private_eqb_strict_eq. Qed.

Corollary eqb_strict_eq_nonval : forall e1 e2, NonVal_eqb_strict e1 e2 = true <-> e1 = e2.
Proof. apply Private_eqb_strict_eq. Qed.

Corollary eqb_strict_eq_val : forall v1 v2, Val_eqb_strict v1 v2 = true <-> v1 = v2.
Proof. apply Private_eqb_strict_eq. Qed.

Corollary eqb_strict_eq_pat : forall p1 p2, Pat_eqb_strict p1 p2 = true <-> p1 = p2.
Proof. apply Private_eqb_strict_eq. Qed.

(** For literals, strict equality and (weakened) value equality agree. *)
Lemma Val_eqb_strict_lit_eqb: forall v l, Val_eqb_strict v (VLit l) = Val_eqb v (VLit l).
Proof.
  intros. destruct v; reflexivity.
Qed.
