Set Implicit Arguments.
(* Load the CFML library. *)
Require Import ssreflect.
Require Import CFML.CFLib.
Require Import TLC.LibIntTactics TLC.LibFun.

Require Import GraphModel RawGraph.
Require Import GraphFunctionalInvariants GraphCostInvariants.
Require Import Forward_traversal_proof.

(******************************************************************************)
(* The representation predicate for the whole graph with invariants. *)

Section Graph.

Context `{GM: GraphModel node}.

Definition ϕ G L :=
  2 * potential_cst * (potential G L + card (edges G)).

Definition IsGraph g G : hprop :=
  Hexists L M I,
  IsRawGraph g G L M I
  \* \$ ϕ G L
  \* \[ Inv G L I ].

Definition IsDegradedGraph g G : hprop :=
  Hexists L M I, IsRawGraph g G L M I.

Lemma IsGraph_open : forall g G,
  IsGraph g G ==>
  Hexists L M I, IsRawGraph g G L M I \* \$ ϕ G L \* \[ Inv G L I ].
Proof. intros. xunfolds~ IsGraph. Qed.

Lemma IsGraph_close : forall g G L M I,
  Inv G L I ->
  IsRawGraph g G L M I \* \$ ϕ G L ==> IsGraph g G.
Proof. intros. xunfolds~ IsGraph. Qed.

Lemma ϕ_nonneg : forall G L I,
  Inv G L I ->
  0 <= ϕ G L.
Proof.
  intros. unfold ϕ. forwards~: Inv_potential_nonneg. lets: potential_cst_nonneg.
  math_nia.
Qed.

(* [Graph] and [DegradedGraph] are affine: they can be GCd (since the underlying
   graph is, and the amount of credits stored in Graph is nonnegative) *)

Lemma affine_prop_r : forall H (P: Prop),
  (P -> affine H) ->
  affine (H \* \[ P ]).
Proof.
  introv A. unfold affine in *. intros h Hh.
  rewrite star_comm in Hh. apply heap_star_prop_elim in Hh as (?&?). auto.
Qed.

Hint Resolve IsRawGraph_affine : affine.

Lemma IsGraph_affine : forall g G,
  affine (IsGraph g G).
Proof.
  intros. unfold IsGraph.
  affine. intros L. affine. intros M. affine. intros I.
  apply affine_star; [affine|].
  apply affine_prop_r. intros ?. affine. rewrite le_zarith. applys~ ϕ_nonneg.
Qed.

(* As an immediate corrolary, IsGraph is GC-able *)
Lemma IsGraph_GC : forall g G,
  IsGraph g G ==> \GC.
Proof. intros. apply hsimpl_gc, IsGraph_affine. Qed.

Lemma IsDegradedGraph_affine : forall g G,
  affine (IsDegradedGraph g G).
Proof. intros. unfold IsDegradedGraph. affine. Qed.

Lemma IsGraph_init : forall g M,
  IsRawGraph g graph_empty (const 1) M (const \{}) ==>
  IsGraph g graph_empty.
Proof.
  intros. hchange IsGraph_close.
  - apply Inv_init.
  - rewrite /ϕ /const graph_empty_edges card_empty Z.add_0_r.
    rewrite potential_graph_empty Z.mul_0_r credits_zero_eq. hsimpl.
  - hsimpl.
Qed.

End Graph.

Hint Resolve IsGraph_affine : affine.
Hint Resolve IsDegradedGraph_affine : affine.