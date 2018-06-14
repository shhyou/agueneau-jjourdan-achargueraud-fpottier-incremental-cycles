Set Implicit Arguments.

From TLC Require Import LibInt LibRelation LibSet LibMap LibTactics.
Require Import Graph.

Require Import Entry.
Require Import GraphImpl.

Open Scope graph_scope.
Open Scope Z_scope.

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

(* todo: dans TLCBuffer: injective sur les map *)

(* todo: move *)
Definition acyclic G :=
    forall x,
    tclosure (has_edge G) x x ->
    False.

Record Inv G L I E : Prop := {
  Inv_acyclic :
    acyclic G;
  Inv_pseudotopo :
    forall x y,
    has_edge G x y ->
    L x <= L y;
  Inv_levels :
    forall x, 1 <= L x;
  Inv_incoming :
    forall x y,
    x \in I y <-> incoming_level G L y x;
  Inv_entries_domain :
    dom E = nodes G;
  Inv_entries_inj :
    forall x y,
    x \indom E -> y \indom E ->
    E[x] = E[y] ->
    x = y;
}.

Lemma Inv_incoming_extens : forall G L I E x y,
  Inv G L I E ->
  y \in I x ->
  incoming_level G L x y.
Proof.
  intros. rewrites* <-(>> Inv_incoming).
Qed.

Lemma Inv_incoming_in_dom : forall G L I E x,
  Inv G L I E ->
  foreach (fun y => y \in nodes G) (I x).
Proof.
  introv HInv. intros y Hy.
  rewrites* Inv_incoming in Hy.
  forwards: edges_in_nodes y x;
  repeat (match goal with H: _ |- _ => eapply H end; eauto).
Qed.

Lemma Inv_pseudotopo_reachable : forall G L I E x y,
  Inv G L I E ->
  reachable (has_edge G) x y ->
  L x <= L y.
Proof.
  intros. applys~ rtclosure_ind_l (has_edge G) (fun x y => L x <= L y).
  { math. }
  { intros. forwards*: Inv_pseudotopo. math. }
Qed.
