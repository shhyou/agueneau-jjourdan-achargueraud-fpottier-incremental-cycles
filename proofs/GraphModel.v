From TLC Require Import LibSet LibList LibRelation LibTactics.

Ltac auto_tilde ::= intuition jauto.

(********************************************************************)
(* ** Representation of graphs with oriented, unlabeled edges *)

(** Axiomatization of a graph structure *)

Parameter graph : Type -> Type.
Parameter nodes : forall {N}, graph N -> set N.
Parameter edges : forall {N}, graph N -> set (N * N).

Parameter edges_in_nodes : forall N (G : graph N) x y,
  (x,y) \in edges G -> x \in nodes G /\ y \in nodes G.

Parameter graph_add_node : forall {N}, graph N -> N -> graph N.
Parameter graph_add_edge : forall {N}, graph N -> N * N -> graph N.

Parameter finite_graph : forall N (G : graph N), finite (nodes G).
Parameter finite_graph_edges : forall N (G : graph N), finite (edges G).

Notation "G \++ x" := (@graph_add_node _ G x)
  (at level 50, left associativity) : graph_scope.
Notation "G \+> e" := (@graph_add_edge _ G e)
  (at level 50, left associativity) : graph_scope.

(** Derived definition for working with graphs *)

Definition out_edges {N} (G : graph N) i :=
  set_st (fun j => (i,j) \in edges G).

Definition has_edge {N} (G : graph N) x y :=
  (x,y) \in edges G.

(********************************************************************)

Definition acyclic {N} (G : graph N) :=
  forall x, tclosure (has_edge G) x x -> False.

(********************************************************************)
(* ** Basic well-formedness facts on graphs *)

Lemma out_edges_has_edge : forall N (G : graph N) i j,
  j \in out_edges G i <-> has_edge G i j.
Proof using.
  intros. unfold has_edge, out_edges. rewrite~ in_set_st_eq.
Qed.

Lemma has_edge_nodes : forall N (G : graph N) x y,
  has_edge G x y -> x \in nodes G /\ y \in nodes G.
Proof using.
  =>> M. rewrite <- out_edges_has_edge in M. applys* edges_in_nodes.
Qed.

Lemma has_edge_in_nodes_l : forall N (G : graph N) x y,
  has_edge G x y -> x \in nodes G. (* trivial *)
Proof using. intros. forwards*: has_edge_nodes. Qed.

Lemma has_edge_in_nodes_r : forall N (G : graph N) x y,
  has_edge G x y -> y \in nodes G. (* trivial *)
Proof using. intros. forwards*: has_edge_nodes. Qed.

Parameter has_edge_add_edge : forall N (G: graph N) x y x' y',
  has_edge (graph_add_edge G (x, y)) x' y' = (has_edge G x' y' \/ (x = x' /\ y = y')).

Parameter nodes_add_edge : forall N (G: graph N) x y,
  nodes (graph_add_edge G (x, y)) = nodes G.

Parameter add_edge_redundant : forall N (G: graph N) x y,
  has_edge G x y ->
  graph_add_edge G (x, y) = G.

(******************************************************************************)
(* Hints *)

Create HintDb graph.

Lemma edge_in_nodes_l : forall N (G : graph N) x y,
  has_edge G x y -> x \in nodes G.
Proof. introv H. forwards: edges_in_nodes H. tauto. Qed.

Lemma edge_in_nodes_r : forall N (G : graph N) x y,
  has_edge G x y -> y \in nodes G.
Proof. introv H. forwards: edges_in_nodes H. tauto. Qed.

Hint Resolve edge_in_nodes_l edge_in_nodes_r : graph.

Lemma has_edge_add_edge_old : forall N (G : graph N) x y x' y',
  has_edge G x' y' ->
  has_edge (graph_add_edge G (x, y)) x' y'.
Proof. introv H. rewrite~ has_edge_add_edge. Qed.

Lemma has_edge_add_edge_new : forall N (G : graph N) x y,
  has_edge (graph_add_edge G (x, y)) x y.
Proof. introv. rewrite~ has_edge_add_edge. Qed.

Hint Resolve has_edge_add_edge_old has_edge_add_edge_new : graph.