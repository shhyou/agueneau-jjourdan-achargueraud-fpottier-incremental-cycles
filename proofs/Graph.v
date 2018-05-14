Require Import TLC.LibSet TLC.LibList TLC.LibTactics.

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

Notation "G \++ x" := (@graph_add_node _ G x)
  (at level 0, x at level 200) : graph_scope.
Notation "G \+> e" := (@graph_add_edge _ G e)
  (at level 0, e at level 200) : graph_scope.

(** Derived definition for working with graphs *)

Definition out_edges {N} (G : graph N) i :=
  set_st (fun j => (i,j) \in edges G).

Definition has_edge {N} (G : graph N) x y :=
  (x,y) \in edges G.

Definition path N := list (N * N).

Inductive is_path {N} (G : graph N) : N -> N -> path N -> Prop :=
  | is_path_nil : forall x,
      x \in nodes G ->
      is_path G x x nil
  | is_path_cons : forall x y z p,
     has_edge G x y ->
     is_path G y z p ->
     is_path G x z ((x,y)::p).

Definition reachable {N} (G : graph N) (i j : N) :=
  exists p, is_path G i j p.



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

Lemma reachable_in_nodes_l : forall N (G : graph N) x y,
  reachable G x y -> x \in nodes G.
Proof using.
  =>> (p&M). destruct M. auto. applys* has_edge_in_nodes_l.
Qed.

Lemma reachable_in_nodes_r : forall N (G : graph N) x y,
  reachable G x y -> y \in nodes G.
Proof using. =>> (p&M). induction* M. Qed.

Lemma reachable_self : forall N (G : graph N) i,
  i \in nodes G ->
  reachable G i i.
Proof using. intros. exists (nil:path N). constructor~. Qed.

Lemma reachable_edge : forall N (G : graph N) i j,
  has_edge G i j ->
  reachable G i j.
Proof using. (* trivial *)
  =>> M. exists ((i,j)::nil). constructor~. constructor~.
  applys* has_edge_in_nodes_r.
Qed.

Lemma reachable_trans : forall N (G : graph N) i j k,
  reachable G i j ->
  reachable G j k ->
  reachable G i k.
Proof using. (* basic induction *)
  =>> (p1&M1) (p2&M2). exists (p1++p2).
  induction M1; rew_list.
  { auto. }
  { constructor~. }
Qed.

Lemma reachable_trans_edge : forall N (G : graph N) i j k,
  reachable G i j ->
  has_edge G j k ->
  reachable G i k.
Proof using. (* trivial *)
  =>> M1 M2. applys* reachable_trans. applys* reachable_edge.
Qed.
