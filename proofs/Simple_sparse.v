From Coq Require Import ZArith Reals.

Require Simple_sparse_ml Simple_sparse_proof.
Require Import GraphImpl.
Require Import GraphModel.
Require Import Graph.

From TLC Require Import LibSet LibRelation.
From BigO Require Import Dominated.
From CFML Require Import CFLib.

Section Simple_sparse.

Context `{GM: GraphModel node}.

(* External "potential" cost function that describes the cost of cumulated edge
   and node insertions. Its definition is not exposed. *)
Definition ψ (m n : Z) : Z :=
  Simple_sparse_proof.ψ m n.

(* ψ is O(m * min (m^1/2, n^2/3) + n) *)
Theorem dominated_ψ :
  dominated (product_filterType Z_filterType Z_filterType)
    (fun '(m, n) => ψ m n)
    (fun '(m, n) =>
       m * Z.min (Z.sqrt_up m)
                 (Int_part (Rpower (IZR n) (2/3)))
       + n).
Proof. apply Simple_sparse_proof.dominated_ψ. Qed.

(* Adding a node or an edge costs the variation of ψ *)

(* Adding a node to a graph with m edges and n nodes has cost
   [ψ m (n+1) - ψ m n]
*)
Theorem add_node_spec : forall g G L M v,
  v \notin nodes G ->
  app Simple_sparse_ml.add_node [g v]
    PRE (g ~> Graph G L M \*
         \$ ψ (card (edges G)) (card (nodes G) + 1))
    POST (fun (_:unit) =>
      g ~> Graph (G \++ v) L M \*
      \$ ψ (card (edges G)) (card (nodes G))).
Proof. apply Simple_sparse_proof.add_node_spec. Qed.

(* Adding an edge to a graph with m edges and n nodes has (amortized) cost
   [ψ (m+1) n - ψ m n]
*)
Theorem add_edge_spec : forall g G L M v w,
  v \in nodes G ->
  w \in nodes G ->
  app Simple_sparse_ml.add_edge [g v w]
    PRE (g ~> Graph G L M \*
         \$ ψ (card (edges G) + 1) (card (nodes G)))
    POST (fun (res: Simple_sparse_ml.add_edge_result_) =>
      \$ ψ (card (edges G)) (card (nodes G)) \*
      match res with
      | Simple_sparse_ml.Ok => Hexists L' M',
        g ~> Graph (G \+> (v, w)) L' M'
      | Simple_sparse_ml.Cycle => Hexists L' M' I',
        g ~> GraphImpl G L' M' I' \*
        \[ rtclosure (has_edge G) w v ]
      end).
Proof. apply Simple_sparse_proof.add_edge_spec. Qed.

(* From the specifications for [add_node] and [add_edge], it immediately follows
   that adding k edges and h nodes to a graph with initially m edges and n nodes
   has amortized cost [ψ (m + k) (n + h) - ψ m n].
*)

End Simple_sparse.