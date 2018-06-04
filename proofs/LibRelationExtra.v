Require Import TLC.LibRelation.

Definition reverse {A} (R: binary A): binary A :=
  fun x y => R y x.

Lemma rtclosure_inter : forall A (R1 R2: binary A) x y,
  rtclosure (inter R1 R2) x y ->
  rtclosure R1 x y /\ rtclosure R2 x y.
Admitted.

(* More in DFS/MyRelations.v, Section Reverse *)

Lemma rtclosure_reverse: forall A (R: binary A),
  reverse (rtclosure R) = rtclosure (reverse R).
Admitted.

Lemma use_path_reverse: forall A (R: binary A),
  forall v w,
  rtclosure (reverse R) w v ->
  rtclosure R v w.
Admitted.

Lemma prove_path_reverse: forall A (R: binary A),
  forall v w,
  rtclosure R v w ->
  rtclosure (reverse R) w v.
Admitted.

(***)

Create HintDb rel_crush.

Ltac rel_crush :=
  repeat autounfold with rel_crush;
  tauto.

Hint Unfold rel_incl inter reverse : rel_crush.