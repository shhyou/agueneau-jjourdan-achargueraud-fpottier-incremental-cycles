Require Import TLC.LibRelation TLC.LibTactics TLC.LibEqual.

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

(***)

Create HintDb rel_crush.

Ltac rel_crush :=
  repeat autounfold with rel_crush;
  tauto.

Hint Unfold rel_incl reverse : rel_crush.