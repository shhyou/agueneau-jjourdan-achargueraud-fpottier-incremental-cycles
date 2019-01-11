From TLC Require Import LibSet LibList LibRelation LibTactics LibLogic.
Require Import TLCBuffer LibTacticsExtra LibRelationExtra.
Require Import ssreflect.

Ltac auto_tilde ::= intuition jauto.

(********************************************************************)
(* ** Representation of graphs with oriented, unlabeled edges *)

Class GraphModel (node: Type) := MkGraphModel {
  graph : Type;

  graph_empty : graph;
  graph_add_node : graph -> node -> graph;
  graph_add_edge : graph -> node * node -> graph;

  nodes : graph -> set node;
  edges : graph -> set (node * node);

  graph_empty_nodes : nodes graph_empty = \{};
  graph_empty_edges : edges graph_empty = \{};

  edges_in_nodes g x y :
    (x, y) \in (edges g) ->
    x \in (nodes g) /\ y \in (nodes g);

  finite_graph g :
    finite (nodes g);
  finite_graph_edges g :
    finite (edges g);

  nodes_add_node g x :
    nodes (graph_add_node g x) = nodes g \u \{x};
  edges_add_node g x :
    edges (graph_add_node g x) = edges g;

  nodes_add_edge g x y :
    nodes (graph_add_edge g (x, y)) = nodes g;
  edges_add_edge g x y :
    x \in nodes g ->
    y \in nodes g ->
    edges (graph_add_edge g (x, y)) = edges g \u \{(x, y)};

  prove_graph_eq g1 g2 :
    nodes g1 = nodes g2 ->
    edges g1 = edges g2 ->
    g1 = g2;
}.

Arguments graph node {GraphModel}.

Section Graph.
Context {node} `{GraphModel node}.

(** Derived definition for working with graphs *)

Definition out_edges (G : graph node) i :=
  set_st (fun j => (i,j) \in edges G).

Definition has_edge (G : graph node) x y :=
  (x,y) \in edges G.

(********************************************************************)

Definition acyclic (G : graph node) :=
  forall x, tclosure (has_edge G) x x -> False.

(********************************************************************)
(* ** Basic well-formedness facts on graphs *)

Lemma out_edges_has_edge : forall (G : graph node) i j,
  j \in out_edges G i <-> has_edge G i j.
Proof using.
  intros. unfold has_edge, out_edges. rewrite~ in_set_st_eq.
Qed.

Lemma has_edge_nodes : forall (G : graph node) x y,
  has_edge G x y -> x \in nodes G /\ y \in nodes G.
Proof using.
  =>> M. rewrite <- out_edges_has_edge in M. applys* edges_in_nodes.
Qed.

Lemma has_edge_in_nodes_l : forall (G : graph node) x y,
  has_edge G x y -> x \in nodes G. (* trivial *)
Proof using. intros. forwards*: has_edge_nodes. Qed.

Lemma has_edge_in_nodes_r : forall (G : graph node) x y,
  has_edge G x y -> y \in nodes G. (* trivial *)
Proof using. intros. forwards*: has_edge_nodes. Qed.

Lemma has_edge_add_edge : forall (G: graph node) x y x' y',
  x \in nodes G ->
  y \in nodes G ->
  has_edge (graph_add_edge G (x, y)) x' y' = (has_edge G x' y' \/ (x = x' /\ y = y')).
Proof using.
  introv Hx Hy. unfold has_edge. rewrite~ edges_add_edge.
  rew_logic. rew_set. splits~. invp; substs~. substs~.
Qed.

(* Lemma prove_graph_eq : forall (G1 G2: graph), *)
(*   nodes G1 = nodes G2 -> *)
(*   edges G1 = edges G2 -> *)
(*   G1 = G2. *)
(* Proof. *)
(*   introv HN HE. *)
(*   destruct G1 as [nodes1 edges1 ein1 f1]; simpl in *. *)
(*   destruct G2 as [nodes2 edges2 ein2 f2]; simpl in *. *)
(*   destruct HN, HE. f_equal; apply proof_irrelevance. *)
(* Qed. *)

Lemma add_edge_redundant : forall (G: graph node) x y,
  x \in nodes G ->
  y \in nodes G ->
  has_edge G x y ->
  graph_add_edge G (x, y) = G.
Proof.
  introv Hx Hy HE. apply prove_graph_eq.
  now rewrite~ nodes_add_edge. rewrite~ edges_add_edge.
  unfold has_edge in HE. rew_set. intros [? ?]. rew_set.
  splits~. invp; substs~.
Qed.

Lemma has_edge_add_edge_old : forall (G : graph node) x y x' y',
  x \in nodes G ->
  y \in nodes G ->
  has_edge G x' y' ->
  has_edge (graph_add_edge G (x, y)) x' y'.
Proof.
  introv Hx Hy HE. unfold has_edge in *. rewrite~ edges_add_edge.
  rew_set. tauto.
Qed.

Lemma has_edge_add_edge_new : forall (G : graph node) x y,
  x \in nodes G ->
  y \in nodes G ->
  has_edge (graph_add_edge G (x, y)) x y.
Proof. introv ? ?. rewrite~ has_edge_add_edge. Qed.

Lemma rel_incl_add_edge : forall (G : graph node) x y,
  x \in nodes G ->
  y \in nodes G ->
  rel_incl (has_edge G) (has_edge (graph_add_edge G (x, y))).
Proof. unfolds~ rel_incl. applys~ has_edge_add_edge_old. Qed.

Ltac auto_tilde ::= eauto with maths.

Lemma add_edge_reachable : forall (G : graph node) x y z,
  x \in nodes G ->
  y \in nodes G ->
  rtclosure (has_edge (graph_add_edge G (x, y))) y z ->
  rtclosure (has_edge G) y z.
Proof.
  introv Hx Hy HR. sets_eq y_: y. rewrite {1}EQy_ in HR. revert HR EQy_.
  induction 1 as [| y' x' z Hx'y'new Hx'y'old Hy'z ] using rtclosure_ind_r.
  { intros ->. apply rtclosure_refl. }
  { intros ->. rewrite~ has_edge_add_edge in Hy'z. destruct Hy'z as [?|[? ?]].
    { applys~ rtclosure_r. }
    { subst y' z. apply rtclosure_refl. } }
Qed.

Lemma acyclic_empty : acyclic graph_empty.
Proof.
  intros x Hx. apply tclosure_inv_l' in Hx as [? [He ?]].
  unfold has_edge in He. rewrite graph_empty_edges in He.
  rew_set in He. auto.
Qed.

Lemma acyclic_add_edge : forall (G : graph node) x y,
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
    induction Hu2 as [u' v' Huv' | v' u' w' Huv' ? Hind] using tclosure_ind_l.
    - false. unfold G' in Huv'. rewrite~ has_edge_add_edge in Huv'. destruct Huv' as [?|[<- <-]].
      + applys~ AG u'. applys~ tclosure_of_rtclosure_r v'.
      + tauto.
    - unfold G' in Huv'. rewrite~ has_edge_add_edge in Huv'. destruct Huv' as [?|[<- <-]].
      { applys~ Hind. applys~ rtclosure_r. }
      { applys~ (>> rtclosure_trans w'). applys~ (>>add_edge_reachable x y).
        applys~ rtclosure_of_tclosure. } }
  applys~ Hxy. applys~ Ind z. splits~. applys~ rtclosure_refl.
Qed.

Lemma acyclic_add_node : forall (G : graph node) x,
  x \notin nodes G ->
  acyclic G ->
  acyclic (graph_add_node G x).
Proof.
  introv Hx AG. intros z Hz.
  forwards [Hz_loop | [y [Hz1 Hz2]]] : tclosure_inv_l Hz; clear Hz.
  { rewrite /has_edge edges_add_node in Hz_loop. apply (AG z).
    apply~ tclosure_once. }
  { rewrite /has_edge edges_add_node in Hz1, Hz2. apply (AG z).
    apply tclosure_l with y; autos~. }
Qed.

Lemma card_edges_add_edge : forall (G : graph node) x y,
  x \in nodes G ->
  y \in nodes G ->
  ~ has_edge G x y ->
  card (edges (graph_add_edge G (x, y))) = card (edges G) + 1.
Proof.
  introv ? ? Hxy. rewrite edges_add_edge // card_disjoint_union ?card_single //.
  now apply finite_graph_edges.
  now apply finite_single.
  rew_set. intros [? ?]. rew_set. unfold has_edge in Hxy. congruence.
Qed.

Lemma card_nodes_add_node : forall (G : graph node) x,
  x \notin nodes G ->
  card (nodes (graph_add_node G x)) = card (nodes G) + 1.
Proof.
  introv Hx. rewrite nodes_add_node card_disjoint_union ?card_single //.
  now apply finite_graph.
  now apply finite_single.
  rew_set. intro. rew_set. unfolds in Hx. intros ? ->. auto.
Qed.

Lemma card_out_edges_as_list : forall G x,
  card (out_edges G x) =
  length (map snd (filter (fun '(u, v) => u = x) (to_list (edges G)))).
Proof.
  intros. apply list_repr_inv_card. split.
  { assert (HH: noduplicates (to_list (edges G))).
    { eapply noduplicates_of_list_repr.
      apply list_repr_to_list_of_finite. apply finite_graph_edges. }
    revert HH. generalize (to_list (edges G)).
    induction 1 as [|[u v] l' HM Hl HI] using noduplicates_ind .
    - rewrite filter_nil map_nil. apply noduplicates_nil.
    - rewrite filter_cons. case_if.
      + subst u. rewrite map_cons. simpl. apply~ noduplicates_cons.
        intros HM'. forwards~ [uv' [H1 H2]]: map_mem. destruct uv' as [u' v'].
        simpl in H2. subst v'. forwards~ [? ?]: mem_filter_inv. simpl in *. subst~.
      + auto. }
  { intro z. split; intro HH.
    { unfold out_edges. rew_set. forwards~ [[u' v'] [H2 ?]]: map_mem HH.
      simpl in *. subst v'. forwards~ [? ->]: mem_filter_inv H2.
      rewrite~ finite_in_iff_mem_to_list. apply finite_graph_edges. }
    { unfold out_edges in HH. rew_set in HH.
      change z with (snd (x, z)). apply mem_map. apply~ mem_filter.
      rewrite~ <-finite_in_iff_mem_to_list. apply finite_graph_edges. } }
Qed.

End Graph.

Notation "G \++ x" := (@graph_add_node _ _ G x)
  (at level 50, left associativity) : graph_scope.
Notation "G \+> e" := (@graph_add_edge _ _ G e)
  (at level 50, left associativity) : graph_scope.


(******************************************************************************)
(* Hints *)

Create HintDb graph.

Hint Resolve
     has_edge_in_nodes_l has_edge_in_nodes_r
     has_edge_add_edge_old has_edge_add_edge_new
     rel_incl_add_edge
  : graph.
