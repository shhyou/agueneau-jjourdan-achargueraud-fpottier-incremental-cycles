From TLC Require Import LibSet LibList LibRelation LibTactics LibLogic.
Require Import TLCBuffer LibTacticsExtra.

Ltac auto_tilde ::= intuition jauto.

(********************************************************************)
(* ** Representation of graphs with oriented, unlabeled edges *)

(** Axiomatization of a graph structure *)

Record graph (N : Type) := MkGraph {
  nodes : set N;
  edges : set (N * N);

  edges_in_nodes x y :
    (x, y) \in edges -> x \in nodes /\ y \in nodes;

  finite_graph :
    finite nodes;

  (* This could be deduced as a lemma from the two properties above,
     but it seems simpler to maintain it as an invariant for now. *)
  finite_graph_edges :
    finite edges;
}.

Arguments nodes {N} g.
Arguments edges {N} g.

Obligation Tactic := idtac.

Program Definition graph_empty {N} : graph N :=
  MkGraph N \{} \{} _ _ _.
Next Obligation. intros. rew_set in *. tauto. Qed.
Next Obligation. intros. apply finite_empty. Qed.
Next Obligation. intros. apply finite_empty. Qed.

Program Definition graph_add_node {N} (G: graph N) (x: N) : graph N :=
  MkGraph N (nodes G \u \{x}) (edges G) _ _ _.
Next Obligation.
  intros N G x x' y' ?. rew_set. lets: edges_in_nodes G x' y'. tauto.
Qed.
Next Obligation.
  intros. apply finite_union. apply finite_graph. apply finite_single.
Qed.
Next Obligation. intros. apply finite_graph_edges. Qed.

Program Definition graph_add_edge {N} (G: graph N) (e : N * N) : graph N :=
  let '(x, y) := e in
  MkGraph N (nodes G)
    (If x \in nodes G /\ y \in nodes G then
       edges G \u \{(x, y)}
     else
       edges G)
    _ _ _.
Next Obligation.
  introv <-. intros x' y'. case_if.
  { unpack. rew_set. intros [?|HP]. now applys~ edges_in_nodes.
    inversion HP. substs~. }
  { intros ?. applys~ edges_in_nodes. }
Qed.
Next Obligation. intros. applys finite_graph. Qed.
Next Obligation.
  intros. case_if; [apply finite_union|]; try apply finite_graph_edges.
  apply finite_single.
Qed.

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

Lemma has_edge_add_edge : forall N (G: graph N) x y x' y',
  x \in nodes G ->
  y \in nodes G ->
  has_edge (graph_add_edge G (x, y)) x' y' = (has_edge G x' y' \/ (x = x' /\ y = y')).
Proof using.
  introv Hx Hy. rew_logic. unfold has_edge. simpl. case_if.
  { rew_set. splits~; [invp|]; substs~. }
  { rew_logic in *. splits~. }
Qed.

Lemma nodes_add_edge : forall N (G: graph N) x y,
  nodes (graph_add_edge G (x, y)) = nodes G.
Proof. reflexivity. Qed.

Lemma prove_graph_eq : forall N (G1 G2: graph N),
  nodes G1 = nodes G2 ->
  edges G1 = edges G2 ->
  G1 = G2.
Proof.
  introv HN HE.
  destruct G1 as [nodes1 edges1 ein1 f1]; simpl in *.
  destruct G2 as [nodes2 edges2 ein2 f2]; simpl in *.
  destruct HN, HE. f_equal; apply proof_irrelevance.
Qed.

Lemma add_edge_redundant : forall N (G: graph N) x y,
  has_edge G x y ->
  graph_add_edge G (x, y) = G.
Proof.
  introv HE. apply prove_graph_eq.
  now rewrite~ nodes_add_edge.
  simpl. case_if~. unfold has_edge in HE. rew_set. intros [? ?].
  rew_set. splits~. invp; substs~.
Qed.

Lemma has_edge_add_edge_old : forall N (G : graph N) x y x' y',
  has_edge G x' y' ->
  has_edge (graph_add_edge G (x, y)) x' y'.
Proof.
  introv H. unfold has_edge. simpl. case_if~. rew_set. tauto.
Qed.

Lemma has_edge_add_edge_new : forall N (G : graph N) x y,
  x \in nodes G ->
  y \in nodes G ->
  has_edge (graph_add_edge G (x, y)) x y.
Proof. introv ? ?. rewrite~ has_edge_add_edge. Qed.

Lemma rel_incl_add_edge : forall N (G : graph N) x y,
  rel_incl (has_edge G) (has_edge (graph_add_edge G (x, y))).
Proof. unfolds~ rel_incl. applys~ has_edge_add_edge_old. Qed.

Ltac auto_tilde ::= eauto with maths.

Lemma add_edge_reachable : forall N (G : graph N) x y z,
  x \in nodes G ->
  y \in nodes G ->
  rtclosure (has_edge (graph_add_edge G (x, y))) y z ->
  rtclosure (has_edge G) y z.
Proof.
  introv Hx Hy H. sets_eq y_: y. rewrite EQy_ in H at 1. revert H EQy_.
  induction 1 as [| y' x' z Hx'y'new Hx'y'old Hy'z ] using rtclosure_ind_r.
  { intros ->. apply rtclosure_refl. }
  { intros ->. rewrite~ has_edge_add_edge in Hy'z. destruct Hy'z as [?|[? ?]].
    { applys~ rtclosure_r. }
    { subst y' z. apply rtclosure_refl. } }
Qed.

Lemma tclosure_inv_l' : forall A (R: binary A) (x y: A),
  tclosure R x y ->
  exists z, R x z /\ rtclosure R z y.
Proof.
  introv H. forwards [?|[z [? ?]]]: tclosure_inv_l H.
  { exists y; splits~. applys rtclosure_refl. }
  { exists z. splits~. applys~ rtclosure_of_tclosure. }
Qed.

Lemma acyclic_add_edge : forall N (G : graph N) x y,
  x \in nodes G ->
  y \in nodes G ->
  acyclic G ->
  ~ rtclosure (has_edge G) y x ->
  acyclic (graph_add_edge G (x, y)).
Proof.
  introv Hx Hy AG Hxy. intros z Hz.
  sets G': (graph_add_edge G (x, y)).
  assert (Ind: forall u, rtclosure (has_edge G) z u /\ tclosure (has_edge G') u z ->
                         rtclosure (has_edge G) y x).
  { intros u (Hu1 & Hu2).
    induction Hu2 as [u' v' Huv' bar| v' u' w' Huv' bar Hind] using tclosure_ind_l.
    - false. unfold G' in Huv'. rewrite~ has_edge_add_edge in Huv'. destruct Huv' as [?|[<- <-]].
      + applys~ AG u'. applys~ tclosure_of_rtclosure_r v'.
      + tauto.
    - unfold G' in Huv'. rewrite~ has_edge_add_edge in Huv'. destruct Huv' as [?|[<- <-]].
      { applys~ Hind. applys~ rtclosure_r. }
      { applys~ (>> rtclosure_trans w'). applys~ (>>add_edge_reachable x y).
        applys~ rtclosure_of_tclosure. } }
  applys~ Hxy. applys~ Ind z. splits~. applys~ rtclosure_refl.
Qed.

(******************************************************************************)
(* Hints *)

Create HintDb graph.

Hint Resolve
     has_edge_in_nodes_l has_edge_in_nodes_r
     has_edge_add_edge_old has_edge_add_edge_new
     rel_incl_add_edge
  : graph.

Global Opaque nodes edges graph_add_node graph_add_edge.