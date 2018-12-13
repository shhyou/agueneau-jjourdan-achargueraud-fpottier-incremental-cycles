Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
Require Import TLC.LibIntTactics.

Require Import GraphModel GraphImpl.
Require Import GraphFunctionalInvariants GraphCostInvariants.
Require Import Forward_traversal_proof.

(******************************************************************************)
(* The representation predicate for the whole graph with invariants. *)

Section Graph.

Context `{GM: GraphModel node}.

Definition ϕ G L :=
  2 * potential_cst * (potential G L + card (edges G)).

Definition Graph G L M r: hprop :=
  Hexists I,
  r ~> GraphImpl G L M I
  \* \$ ϕ G L
  \* \[ Inv G L I ].

(* Boilerplate lemmas for folding/unfolding the predicate *)

Lemma Graph_open : forall r G L M,
  r ~> Graph G L M ==>
  Hexists I, r ~> GraphImpl G L M I \* \$ ϕ G L \* \[ Inv G L I ].
Proof. intros. xunfolds~ Graph. Qed.

Lemma Graph_close : forall r G L M I,
  Inv G L I ->
  r ~> GraphImpl G L M I \* \$ ϕ G L ==> r ~> Graph G L M.
Proof. intros. xunfolds~ Graph. Qed.

Lemma ϕ_nonneg : forall G L I,
  Inv G L I ->
  0 <= ϕ G L.
Proof.
  intros. unfold ϕ. forwards~: Inv_potential_pos. lets: potential_cst_nonneg.
  math_nia.
Qed.

End Graph.

Arguments Graph_close : clear implicits.
Hint Extern 1 (RegisterOpen (Graph _ _ _)) =>
  Provide (@Graph_open _).
Hint Extern 1 (RegisterClose (GraphImpl _ _ _ _)) =>
  Provide (@Graph_close _).
