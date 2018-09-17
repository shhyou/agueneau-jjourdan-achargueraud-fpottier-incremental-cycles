Set Implicit Arguments.

From TLC Require Import LibInt LibRelation LibSet LibMap LibLogic LibTactics
                        LibEpsilon.
Require Import TLCBuffer.
Require Import LibRelationExtra.
Require Import GraphModel Paths.

Require Import Entry.
Require Import GraphImpl.

Open Scope graph_scope.
Open Scope Z_scope.

Ltac auto_tilde ::= eauto with maths.

(******************************************************************************)
(* Functional invariants *)

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

Definition levels_pseudotopo G L :=
  forall x y,
    has_edge G x y ->
    L x <= L y.

Definition enough_edges_below G L x :=
  L x > 1 ->
  L x - 1 <= card (coacc_edges_at_level G L (L x - 1) x).

Record Inv0 G L I E : Prop := {
  Inv_acyclic :
    acyclic G;
  Inv_pseudotopo :
    levels_pseudotopo G L;
  Inv_levels :
    forall x, 1 <= L x;
  Inv_levels_outside_graph :
    forall x, x \notin nodes G -> L x = 1;
  Inv_incoming :
    I = incoming_level G L;
  Inv_entries_domain :
    dom E = nodes G;
  Inv_entries_inj :
    injective E;
}.

Record Inv G L I E : Prop := {
  Inv_Inv0 :
    Inv0 G L I E;
  Inv_edges_at_level x :
    enough_edges_below G L x;
}.

Hint Resolve Inv_Inv0.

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
  rewrites~ (>>Inv_incoming) in Hy.
  forwards: edges_in_nodes y x;
  repeat (match goal with H: _ |- _ => eapply H end; eauto).
Qed.

Lemma pseudotopo_reachable : forall G L x y,
  levels_pseudotopo G L ->
  reachable (has_edge G) x y ->
  L x <= L y.
Proof.
  introv LP R. intros.
  applys~ rtclosure_ind_l (has_edge G) (fun x y => L x <= L y).
  introv He. forwards~: LP.
Qed.

Lemma Inv_pseudotopo_reachable : forall G L I E x y,
  Inv G L I E ->
  reachable (has_edge G) x y ->
  L x <= L y.
Proof.
  intros. forwards~: pseudotopo_reachable. applys~ Inv_pseudotopo.
Qed.

Lemma Inv_reachable_same_level : forall G L I E x y,
  Inv G L I E ->
  reachable (has_edge G) x y ->
  L x = L y ->
  reachable (incoming_level G L) y x.
Proof.
  introv HInv H. apply prove_path_reverse in H. revert x y H.
  lets: ltac_mark. induction 1 using rtclosure_ind_l; gen_until_mark.
  { intros. apply rtclosure_refl. }
  { intros y x z Hedge_xy Hreachable_yz Hreachable_yz_level Hlevel_xz.
    assert (L y = L x).
    { forwards~: Inv_pseudotopo Hedge_xy.
      rewrite <-rtclosure_reverse in Hreachable_yz.
      forwards~: Inv_pseudotopo_reachable Hreachable_yz. }
    applys~ rtclosure_l y. unfolds~ incoming_level. }
Qed.

Lemma Inv_add_edge : forall G L I E x y,
  x \in nodes G ->
  y \in nodes G ->
  Inv0 G L I E ->
  ~ reachable (has_edge G) y x ->
  L x <= L y ->
  (forall z, reachable (has_edge G) y z \/ enough_edges_below G L z) ->
  Inv (G \+> (x, y)) L (If L x = L y then fupdate_add I y x else I) E.
Proof.
  introv Hx Hy HInv Hpath HLxy Henough.
  constructor; [constructor|]; try (now apply HInv).
  { admit. }
  { unfold levels_pseudotopo. intros x' y' Hx'y'.
    rewrite has_edge_add_edge in Hx'y'. branches; [now apply~ HInv|].
    unpack; substs~. }
  { intros z Hz. applys~ Inv_levels_outside_graph.
    assert (nodes (G \+> (x,y)) = nodes G) as <- by admit. autos~. }
  { (* blerg *)
    assert (HEQ: forall (X Y: node -> set node), (forall x y, X x y <-> Y x y) -> X = Y).
    { introv HH. apply LibEqual.fun_ext_1. intro. rew_set. apply HH. }
    assert (HIL: forall G L x y, y \in (incoming_level G L x:set node) = incoming_level G L x y).
    { intros. reflexivity. }

   rewrites~ (>> Inv_incoming HInv).
   case_if.
   { apply LibEqual.fun_ext_1. intro x'. rew_set. intro y'.
     unfold fupdate_add. fupdate_case.
     { subst x'. rew_set. rewrite !HIL. unfold incoming_level.
       rewrite has_edge_add_edge. (* tauto ? *)
       split; intro; repeat first [ branches~ | progress unpack | substs~ ]. }
     { rewrite !HIL. unfold incoming_level. rewrite has_edge_add_edge.
       split; intro; repeat first [ branches~ | progress unpack | substs~ ]. false~. } }
   { apply HEQ. intros x' y'. unfold incoming_level. rewrite has_edge_add_edge.
     split; intro; repeat first [ branches~ | progress unpack | substs~ ]. false~. } }

  { assert (nodes (G \+> (x, y)) = nodes G) as -> by admit.
    apply HInv. }

  { admit. }
Qed.