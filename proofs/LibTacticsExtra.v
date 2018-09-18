From TLC Require Import LibFun LibTactics.

Ltac invp :=
  match goal with H: (_,_) = (_,_) |- _ => inversion H end.

(******************************************************************************)

Goal forall (x y z: nat), x = y -> y = z -> x = z.
  introv_rec.
Abort.

Ltac introx_noarg :=
  lazymatch goal with
  | |- ?P -> ?Q => intro; introx_noarg
  | |- forall _, _ => idtac
  | _ => idtac
  end.

Ltac introx_arg x :=
  hnf;
  match goal with
  | |- ?P -> ?Q => intro; introx_arg x
  | |- forall _, _ => intros x
  end.

Tactic Notation "introx" :=
  introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) :=
  introx_arg I1; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2) :=
  introx I1; introx I2; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) :=
  introx I1; introx I2 I3; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) simple_intropattern(I4) :=
  introx I1; introx I2 I3 I4; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) simple_intropattern(I4) simple_intropattern(I5) :=
  introx I1; introx I2 I3 I4 I5; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) simple_intropattern(I4) simple_intropattern(I5)
 simple_intropattern(I6) :=
  introx I1; introx I2 I3 I4 I5 I6; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) simple_intropattern(I4) simple_intropattern(I5)
 simple_intropattern(I6) simple_intropattern(I7) :=
  introx I1; introx I2 I3 I4 I5 I6 I7; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) simple_intropattern(I4) simple_intropattern(I5)
 simple_intropattern(I6) simple_intropattern(I7) simple_intropattern(I8) :=
  introx I1; introx I2 I3 I4 I5 I6 I7 I8; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) simple_intropattern(I4) simple_intropattern(I5)
 simple_intropattern(I6) simple_intropattern(I7) simple_intropattern(I8)
 simple_intropattern(I9) :=
  introx I1; introx I2 I3 I4 I5 I6 I7 I8 I9; introx_noarg.
Tactic Notation "introx" simple_intropattern(I1) simple_intropattern(I2)
 simple_intropattern(I3) simple_intropattern(I4) simple_intropattern(I5)
 simple_intropattern(I6) simple_intropattern(I7) simple_intropattern(I8)
 simple_intropattern(I9) simple_intropattern(I10) :=
  introx I1; introx I2 I3 I4 I5 I6 I7 I8 I9 I10; introx_noarg.

(******************************************************************************)
(** Related to coq-label **)

Tactic Notation "on" constr(H) tactic(tac) :=
  tac H.

(* Workaround: coq-label does not seem to work as-is with clear *)
Tactic Notation "clear" constr(H) :=
  clear H.
