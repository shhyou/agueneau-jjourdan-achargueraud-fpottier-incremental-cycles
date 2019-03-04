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
Require Import ssreflect.
Require Import PolTac.PolTac.
Require Import elia.
Require Import BigO.CFMLBigO.
Require Import HeapTacticsExtra.

Require Import TLCBuffer LibRelationExtra LibTacticsExtra.
Require Import GraphModel RawGraph Paths.
Require Import GraphFunctionalInvariants.

Open Scope set_scope.
Open Scope graph_scope.

Section ComputeCycle.

Context `{GM: GraphModel vertex}.

Implicit Types G : graph vertex.
Implicit Types L : vertex -> int. (* levels *)
Implicit Types M : vertex -> mark. (* marks *)
Implicit Types I : vertex -> set vertex. (* incoming vertices *)

Local Ltac auto_tilde ::= eauto with graph maths.
Local Ltac done ::= solve [autos~].

(******************************************************************************)

Inductive is_path {A} R : list A -> binary A :=
  | is_path_nil : forall x y,
    R x y ->
    is_path R nil x y
  | is_path_cons : forall x y z l,
    R x y ->
    is_path R l y z ->
    is_path R (y :: l) x z.

Lemma tclosure_is_path A (R: binary A) : forall (x y: A),
  tclosure R x y ->
  exists l, is_path R l x y.
Proof.
  induction 1 using tclosure_ind_l.
  { exists (@nil A). auto using is_path_nil. }
  { destruct IHtclosure as [l Hl]. exists (y::l).
    auto using is_path_cons. }
Qed.

Lemma is_path_tclosure A (R: binary A) : forall (x y: A) l,
  is_path R l x y ->
  tclosure R x y.
Proof.
  induction 1; try now constructor~. eauto using tclosure_l.
Qed.

Lemma is_path_nil_inv A (R: binary A): forall (x y:A),
  is_path R nil x y ->
  R x y.
Proof. introv H; inversion H; eauto. Qed.

Lemma is_path_last_inv A (R: binary A): forall (x y z:A) l,
  is_path R (l & y) x z ->
  is_path R l x y /\ R y z.
Proof.
  introv. revert x y z. induction l.
  { intros. rew_listx in H. inversion H; subst.
    inversion H5; subst. split~. constructor~. }
  { intros. rew_listx in H. inversion H; subst.
    forwards~ [? ?]: IHl. split~. constructor~. }
Qed.

Lemma is_path_last A (R: binary A): forall (x y z: A) l,
  is_path R l x y ->
  R y z ->
  is_path R (l & y) x z.
Proof.
  introv. revert x y z.
  induction l; introv Hp ?; inversion Hp; subst; repeat constructor~.
Qed.

Lemma covariant_is_path A (R1 R2: binary A) (x y: A) l :
  is_path R1 l x y ->
  rel_incl R1 R2 ->
  is_path R2 l x y.
Proof.
  introv HP HI. induction HP; unfold rel_incl in *; constructor~.
Qed.

Lemma is_path_reverse A (R: binary A) (x y: A) l :
  is_path R l x y ->
  is_path (reverse R) (rev l) y x.
Proof.
  revert x y. induction l using list_ind_last; intros.
  { intros. constructor~. forwards~: is_path_nil_inv. }
  { rew_list. forwards~ [? ?]: is_path_last_inv. constructor~. }
Qed.

Lemma list_of_parents_spec :
  specZ [cost \in_O (fun n => n)] (
    forall g x y acc G M Ms L I P edge,
    (forall z p,
      z \in vertices G ->
      P z = Some p ->
      p \in vertices G) ->
    (forall x, ~ tclosure edge x x) ->
    x \in vertices G ->
    y \in vertices G ->
    x <> y ->
    reachable (with_parents P edge) x y ->
    app list_of_parents [g y x acc]
      PRE (IsRawGraph g G L M Ms I P)
      POST (fun l' => Hexists l,
        \$ (- cost (length l)) \*
        IsRawGraph g G L M Ms I P \*
        \[ l' = l ++ acc /\ is_path (with_parents P edge) l x y ])).
Proof.
  xspecO_refine recursive. introv _M D _g.
  introv Hvis HA Hx Hy Hxy Hpath.
  forwards [l Hl]: tclosure_is_path x y.
  { forwards~: rtclosure_inv_rclosure_or_tclosure.
    branches~. false. }

  clear Hpath. revert acc y Hy Hxy Hl.
  induction l as [| z l' IHl] using list_ind_last.
  { intros. forwards [? ?]: is_path_nil_inv Hl.
    xcf. xpay. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xif; [| now false].
    xret. hsimpl (@nil vertex). rew_listx. 2: split~.
    hsimpl_credits. rewrite le_zarith. defer. }
  { intros. forwards~ [? He]: is_path_last_inv Hl.
    clear Hl. destruct He as [He HPy].
    xcf. xpay. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xif.
    { subst z. false. apply (HA x). applys covariant_tclosure.
      2: eauto using is_path_tclosure. rel_crush. }
    lets~: IHl z __ __ __. xapp~.
    intro l''. hpull. intros ll [Hl'' ?]. hsimpl (ll & z).
    { rew_list. hsimpl_credits. rewrite le_zarith.
      asserts~ Hll: (0 <= length ll). generalize ll Hll. defer. }
    rew_listx. split~. applys~ is_path_last. split~. }

  close_cost.
  begin defer assuming a b c. exists (fun n => If 0 <= n then a*n+b else c). split.
  { split. { case_if~. pols. defer. } intros. case_if~. case_if~. pols. defer. }
  cleanup_cost.
  { defer?: (0 <= a). intros ? ? ?. do 2 case_if; try math_nia.
    defer?:(c <= b). math_nia. }
  { apply dominated_transitive with (fun n:Z_filterType => a*n+b).
    { apply dominated_ultimately_eq. exists 0. intros. case_if~. }
    dominated. }
  { intros. deferred;intros. case_if~. defer?:(0 <= b). math_nia. defer. }
  end defer. elia.
Qed.

End ComputeCycle.

Hint Extern 1 (RegisterSpec list_of_parents) =>
  Provide (provide_specO list_of_parents_spec).
