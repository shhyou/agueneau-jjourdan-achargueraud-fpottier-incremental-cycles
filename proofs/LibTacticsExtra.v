From TLC Require Import LibFun LibTactics.
Require Import ZArith.

Ltac invp :=
  match goal with H: (_,_) = (_,_) |- _ => inversion H end.

Ltac case_max :=
  match goal with |- context [Z.max ?n ?m] =>
    destruct (Z.max_spec_le n m) as [(_ & ->) | (_ & ->)]
  end.
