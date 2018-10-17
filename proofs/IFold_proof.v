Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation.

Require Import TLCBuffer CFIteration LibTacticsExtra.
Require Import BigO.CFMLBigO.
Require Import Psatz.

(******************************************************************************)
Require Import BigO.Filter.
(* FIXME: without it, cleanup_cost fails...??? *)

Require Import BigO.Monotonic.
Require Import BigO.Dominated.
Require Import BigO.UltimatelyGreater.

Ltac case_max :=
  match goal with |- context [Z.max ?n ?m] =>
    destruct (Z.max_spec_le n m) as [(? & ->) | (? & ->)]
  end.

(*
Lemma ifold_spec : forall A (l: list A) B Inv,
  InterruptibleFold Simple_sparse_ml.ifold
    (@ccai_normal A B)
    (* permitted sequences of visited elements *)
    (fun visited => prefix visited l)
    (* complete sequences of visited elements *)
    (fun visited => visited = l)
    (@length A)
    Inv (fun (c: list A) => \[c = l]) (fun (c: list A) => \[c = l]).
Proof.
  intros. unfold ccai_normal.
  xspecO_refine recursive. intros costf M D ? f c S acc.
  xpull; intros <-.
  pose (c' := c).
  enough (
    PRE \$ costf (length c') \* Inv nil acc true
    POST fun '(accu, continue) =>
         Hexists xs,
         \[ c = c] \* Inv xs accu continue \* \[ (if continue then xs = c else prefix xs c)]
    CODE (app ifold [f c' acc])
  ) by auto.
  pose (xs := @nil A). change (Inv nil acc true) with (Inv xs acc true).
  asserts~ HH: (xs ++ c' = c). gen S acc. revert HH.
  generalize c' xs. subst xs c'.
  induction c'.
  { intros. rew_listx in HH. xcf. rewrite length_nil.
    weaken. xpay. xmatch. xrets~. rew_cost. defer. }
  { introv E S. xcf. rewrite length_cons.
    weaken. xpay. xmatch;[]. xlet as [accu continue]. xapps~.
    { rewrite <-E. applys~ prove_prefix_snoc. }
    xpull. intros _. xif.
    { xapp. { subst c. rew_listx~. } intros. apply~ S. }
    { xrets~. applys* prove_prefix_snoc. }
    { rew_cost. forwards~ HL: length_nonneg c'.
      generalize (length c') HL. defer. } }
  close_cost.

  begin defer assuming a b.
  exists (fun n => If n < 0 then 1 else a * n + b).
  repeat split.
  { case_if~. ring_simplify. defer. }
  { intros. case_if; [math|]. case_if; [math|].
    ring_simplify. defer Ha: (0 <= a).
    rewrite Z.max_l; [| deferred; math_nia].
    defer ?: (1 <= a). math. }
  cleanup_cost.

  { deferred;=>. intros ? ? ?. case_if~; case_if~; math_nia. }
  { admit. }
  { intros. deferred. case_if~; math_nia. }
  end defer.
  exists 1 1. math.
Qed.
*)

Lemma ifold_spec :
  spec1 [cost] (
    forall A (l: list A) B Inv,
    InterruptibleFold Simple_sparse_ml.ifold
      (@ccai_normal A B)
      (* permitted sequences of visited elements *)
      (fun visited => prefix visited l)
      (* complete sequences of visited elements *)
      (fun visited => visited = l)
      Inv (fun (c: list A) => \[c = l]) (fun (c: list A) => \[c = l])
      (cost tt) (cost tt)
  ).
Proof.
  xspecO_refine recursive. intros costf M D ?. intros ? ? ? ? f c S acc.
  unfold ccai_normal in S. xpull; intros <-.
  pose (c' := c).
  enough (
    PRE \$ costf tt \* Inv nil acc true
    POST fun '(accu, continue) =>
         Hexists xs,
         \[ c = c] \* Inv xs accu continue \* \[ (if continue then xs = c else prefix xs c)]
    CODE (app ifold [f c' acc])
  ) by auto.
  pose (xs := @nil A). change (Inv nil acc true) with (Inv xs acc true).
  asserts~ HH: (xs ++ c' = c). gen S acc. revert HH.
  generalize c' xs. subst xs c'.
  induction c'.
  { intros. rew_listx in HH. xcf.
    weaken. xpay. xmatch. xrets~. rew_cost. defer. }
  { introv E S. xcf.
    weaken. xpay. xmatch;[]. xlet as [accu continue]. xapps~.
    { rewrite <-E. applys~ prove_prefix_snoc. }
    xpull. intros _. xif.
    { xapp. { subst c. rew_listx~. } intros. apply~ S. }
    { xrets~. applys* prove_prefix_snoc. }
    { rew_cost. defer. (* forwards~ HL: length_nonneg c'. *)
      (* generalize (length c') HL. defer. *) } }
  close_cost.

  exists (fun (_:unit) => 1). repeat split; try math.
  cleanup_cost. monotonic. dominated. math.
Qed.

Hint Extern 1 (RegisterSpec ifold) =>
  Provide (provide_specO ifold_spec).

(* Derived spec, where the invariant takes the list of *remaining* elements,
   instead of the list of already visited ones.
*)
Lemma ifold_remaining_spec :
  spec1 [cost] (
    forall A B Inv (l: list A) (f:func),
    (forall x xs (accu:B),
       suffix (x :: xs) l ->
       app f [x accu]
         PRE (Inv (x :: xs) accu true)
         POST (fun '(accu, continue) =>
                 Inv xs accu continue \*
                 if continue then \$ cost tt else \[])) ->
    forall accu,
    app ifold [f l accu]
      PRE (Inv l accu true \* \$ cost tt)
      POST (fun '(accu, continue) => Hexists xs,
        Inv xs accu continue \* \[ if continue then xs = nil else suffix xs l ])
  ).
Proof.
  xspecO (cost ifold_spec).
  { introv S. intros.
    xapp~ l (fun xs accu continue =>
      Hexists xs', Inv xs' accu continue \* \[ xs ++ xs' = l ]
    ).
    { introv HP. xpull. intros _ xs' <-. unfold ccai_normal.
      forwards~ [xs'' ?]: use_prefix_snoc HP. subst xs'.
      xapp xs''. now exists*. intros [? ?]. hsimpl; rew_list~. }
    { intros [? ?]. hsimpl. case_if; subst.
      { forwards*: self_eq_app_l_inv. }
      { exists*. } }
  }
  ultimately_greater. monotonic. dominated.
Qed.

(******************************************************************************)

Lemma continue_with_spec :
  spec1 [cost] (
    forall A (x: A),
    app continue_with [x]
      PRE (\$ cost tt)
      POST (fun '(y, b) => \[ y = x /\ b = true ])).
Proof.
  xspecO_refine straight_line. xcf_go~.
  cleanup_cost. monotonic. dominated.
Qed.

Hint Extern 1 (RegisterSpec continue_with) =>
  Provide (provide_specO continue_with_spec).

Lemma break_with_spec :
  spec1 [cost] (
    forall A (x: A),
    app break_with [x]
      PRE (\$ cost tt)
      POST (fun '(y, b) => \[ y = x /\ b = false ])).
Proof.
  xspecO_refine straight_line. xcf_go~.
  cleanup_cost. monotonic. dominated.
Qed.

Hint Extern 1 (RegisterSpec break_with) =>
  Provide (provide_specO break_with_spec).

Ltac xbreakcontinue_core :=
  let b := fresh in
  let H := fresh in
  xapp; intros [? b]; xpull; intros [-> H];
  first [ rewrite <-isTrue_eq_false_eq, isTrue_istrue in H
        | rewrite istrue_eq_eq_true in H ];
  subst b;
  hsimpl.

Tactic Notation "xcontinue" :=
  xbreakcontinue_core.
Tactic Notation "xbreak" :=
  xbreakcontinue_core.

Tactic Notation "xcontinue" "~" :=
  xcontinue; auto_tilde.
Tactic Notation "xbreak" "~" :=
  xbreak; auto_tilde.
