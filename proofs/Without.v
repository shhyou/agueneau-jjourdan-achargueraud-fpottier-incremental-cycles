Set Implicit Arguments.

From TLC Require Import LibSet LibListZ LibLogic LibTactics.

Open Scope set_scope.

Definition without {A} (continue: bool) (ys' ys: list A): set A :=
  if continue then
    \set{ y | mem y ys /\ ~ mem y ys' }
  else
    to_set ys.

Lemma without_false_incl : forall A continue (ys' ys'' ys: list A),
  without continue ys' ys \c without false ys'' ys.
Proof.
  intros. unfold without. case_if.
  { rew_set. intro. rew_set. tauto. }
  { apply incl_refl. }
Qed.

Hint Resolve without_false_incl.

Lemma without_step : forall A (x:A) ys' y ys,
  x <> y ->
  x \in without true ys' ys ->
  x \in without true (ys' & y) ys.
Proof.
  introv Hxy HW. unfold without in *. rew_set in *. rew_listx.
  rew_logic. tauto.
Qed.

Lemma without_everything : forall A (ys: list A),
  without true ys ys = \{}.
Proof.
  intros. unfold without. rew_set. intro. rew_set. tauto.
Qed.
