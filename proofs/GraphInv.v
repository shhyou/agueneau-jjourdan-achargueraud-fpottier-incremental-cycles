Set Implicit Arguments.

From TLC Require Import LibInt LibRelation LibSet LibMap LibTactics.
Require Import Graph.

Require Import Entry.
Require Import GraphImpl.

Open Scope graph_scope.
Open Scope Z_scope.

Ltac auto_tilde ::= eauto with maths.

(******************************************************************************)
(* Functional invariants *)

Notation reachable := rtclosure.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

Definition incoming_level G L : binary node :=
  fun x y => has_edge G y x /\ L y = L x.

Hint Unfold incoming_level : rel_crush.

Definition levels_pseudotopo G L :=
  forall x y,
    has_edge G x y ->
    L x <= L y.

Definition incoming_level_valid G L I :=
  forall x y,
    x \in I y <-> incoming_level G L y x.

Record Inv G L I E : Prop := {
  Inv_acyclic :
    acyclic G;
  Inv_pseudotopo :
    levels_pseudotopo G L;
  Inv_levels :
    forall x, 1 <= L x;
  Inv_incoming :
    incoming_level_valid G L I;
  Inv_entries_domain :
    dom E = nodes G;
  Inv_entries_inj :
    injective E;
}.

Lemma Inv_incoming_extens : forall G L I E x y,
  Inv G L I E ->
  y \in I x ->
  incoming_level G L x y.
Proof.
  intros. rewrites~ <-(>> Inv_incoming).
Qed.

Lemma Inv_incoming_in_dom : forall G L I E x,
  Inv G L I E ->
  foreach (fun y => y \in nodes G) (I x).
Proof.
  introv HInv. intros y Hy.
  rewrites~ (>>Inv_incoming y x) in Hy.
  forwards: edges_in_nodes y x;
  repeat (match goal with H: _ |- _ => eapply H end; eauto).
Qed.

Lemma Inv_pseudotopo_reachable : forall G L I E x y,
  Inv G L I E ->
  reachable (has_edge G) x y ->
  L x <= L y.
Proof.
  intros. applys~ rtclosure_ind_l (has_edge G) (fun x y => L x <= L y).
  introv He. forwards~: Inv_pseudotopo He.
Qed.
