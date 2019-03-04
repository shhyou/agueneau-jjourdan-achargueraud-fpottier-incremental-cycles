Require Import TLC.LibRelation TLC.LibTactics TLC.LibEqual.
Require Import List.
Import ListNotations.

Definition rel_pfun {A} (f: A -> option A): binary A :=
  fun (x y: A) => f x = Some y.

Lemma functional_rel_pfun: forall A (f: A -> option A),
  functional (rel_pfun f).
Proof.
  intros. intros x y z H1 H2. unfold rel_pfun in *. congruence.
Qed.

(*****)

Inductive list_as_path {A} R : list A -> binary A :=
  | list_as_path_nil : forall (x: A),
    list_as_path R nil x x
  | list_as_path_cons : forall (x y z: A) (l: list A),
    R x y ->
    list_as_path R l y z ->
    list_as_path R (y :: l) x z.

Lemma list_as_path_rtclosure A (R: binary A) : forall l (x y: A),
  list_as_path R l x y ->
  rtclosure R x y.
Proof.
  induction l; intros x y H.
  { inversion H; subst. apply rtclosure_refl. }
  { inversion H; subst. eapply rtclosure_l; eauto. }
Qed.

Lemma rtclosure_list_as_path A (R: binary A) : forall (x y: A),
  rtclosure R x y ->
  exists l, list_as_path R l x y.
Proof.
  induction 1 using rtclosure_ind_l.
  { exists (@nil A). apply list_as_path_nil. }
  { destruct IHrtclosure as [l Hl]. exists (y :: l).
    eapply list_as_path_cons; eauto. }
Qed.

(* Lemma functional_rtclosure_list_as_path A (R: binary A) : forall (x y: A), *)
(*   functional R -> *)
(*   rtclosure R x y -> *)
(*   exists! l, list_as_path R l x y. *)
(* Proof. *)
(*   intros * FR. induction 1 using rtclosure_ind_l. *)
(*   { exists (@nil A). split. apply list_as_path_nil. } *)
(*   { destruct IHrtclosure as [l Hl]. exists (y :: l). *)
(*     eapply list_as_path_cons; eauto. } *)
(* Qed. *)

(*****)

Definition reverse {A} (R: binary A): binary A :=
  fun x y => R y x.

(* More in DFS/MyRelations.v, Section Reverse *)

Lemma use_path_reverse: forall A (R: binary A),
  forall v w,
  rtclosure (reverse R) w v ->
  rtclosure R v w.
Proof.
  induction 1 using rtclosure_ind_l.
  - apply rtclosure_refl.
  - apply rtclosure_r with y; auto.
Qed.

Lemma prove_path_reverse: forall A (R: binary A),
  forall v w,
  rtclosure R v w ->
  rtclosure (reverse R) w v.
Proof.
  induction 1 using rtclosure_ind_l.
  - apply rtclosure_refl.
  - apply rtclosure_r with y; auto.
Qed.

Lemma rtclosure_reverse: forall A (R: binary A),
  reverse (rtclosure R) = rtclosure (reverse R).
Proof.
  intros. extens. intros v w; split; intros.
  eauto using prove_path_reverse.
  unfold reverse. eauto using use_path_reverse.
Qed.

Lemma use_tclosure_reverse: forall A (R: binary A),
  forall v w,
  tclosure (reverse R) w v ->
  tclosure R v w.
Proof.
  induction 1 using tclosure_ind_l.
  - apply~ tclosure_once.
  - apply tclosure_r with y; auto.
Qed.

Lemma prove_tclosure_reverse: forall A (R: binary A),
  forall v w,
  tclosure R v w ->
  tclosure (reverse R) w v.
Proof.
  induction 1 using tclosure_ind_l.
  - apply~ tclosure_once.
  - apply tclosure_r with y; auto.
Qed.

Lemma tclosure_reverse: forall A (R: binary A),
  reverse (tclosure R) = tclosure (reverse R).
Proof.
  intros. extens. intros v w; split; intros.
  eauto using prove_tclosure_reverse.
  unfold reverse. eauto using use_tclosure_reverse.
Qed.

Lemma tclosure_inv_l' : forall A (R: binary A) (x y: A),
  tclosure R x y ->
  exists z, R x z /\ rtclosure R z y.
Proof.
  introv H. forwards [?|[z [? ?]]]: tclosure_inv_l H.
  { exists y; splits~. applys rtclosure_refl. }
  { exists z. splits~. applys~ rtclosure_of_tclosure. }
Qed.

(***)

Create HintDb rel_crush.

Ltac rel_crush :=
  repeat autounfold with rel_crush;
  tauto.

Hint Unfold rel_incl reverse : rel_crush.

Ltac rel_covariant :=
  now (eapply covariant_rtclosure; [ | now autos~ ]; rel_crush).