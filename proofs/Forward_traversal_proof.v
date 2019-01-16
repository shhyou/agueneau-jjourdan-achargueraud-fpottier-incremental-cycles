Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation.

Require Import TLCBuffer LibRelationExtra CFIteration LibTacticsExtra.
Require Import GraphModel RawGraph Paths.
Require Import GraphFunctionalInvariants GraphCostInvariants.
Require Import IFold_proof.

Require Import BigO.CFMLBigO.
Require Import elia.
Require Import ssreflect.
Require Import PolTac.PolTac.

Require Traversal.

Open Scope set_scope.
Open Scope graph_scope.

Section Forward_traversal.

Context `{GM: GraphModel node}.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

Local Ltac auto_tilde ::= eauto with graph maths.
Local Ltac done ::= solve [autos~].

(******************************************************************************)

Definition edge_to_upd G L0 new_level :=
  fun x y => has_edge G x y /\ L0 x < new_level.

Hint Unfold edge_to_upd : rel_crush.
Hint Extern 1 (edge_to_upd _ _ _ _ _) => now (unfold edge_to_upd; splits~).

Definition incoming_partial G L (visited_edge: set (node * node)) I y :=
     I y \c incoming_level G L y
  /\ (forall x, incoming_level G L y x -> ~ x \in I y -> ~ (x, y) \in visited_edge).

(* par contraposée *)
(* (incoming_level G L y \n dom visited_edge) \c I y \c incoming_level G L y *)

Record invf
       G L0 L M I0 I (new_level: int) (source: node) (target: set node)
       (visited: set node) (visited_edge: set (node * node))
       (stack: list node) (processing: list (node * node))
  :=
{
  invf_trav:
    Traversal.Inv
      G (edge_to_upd G L0 new_level)
      source target
      visited visited_edge
      stack processing;

  invf_visited_level x:
    x \in visited -> new_level <= L x;

  invf_notvisited_level x:
    ~ x \in visited -> L x = L0 x;

  invf_level_increases x:
        L x = L0 x
    \/ (L0 x < L x /\ L x = new_level);

  invf_stack: Forall (fun x =>
       L x = new_level
    /\ L0 x < new_level
  ) stack;

  invf_level_source :
    L source = new_level;

  invf_levels_pseudotopo:
    levels_pseudotopo G L0;

  invf_incoming0:
    I0 = incoming_level G L0;

  invf_incoming_notvisited y:
    ~ y \in visited ->
    I y = I0 y;

  invf_incoming_visited y:
    y \in visited ->
    incoming_partial G L visited_edge I y;
    (* couper incoming_partial en deux invariants *)

  invf_incoming_monotonic_above_level y:
    new_level <= L0 y ->
    I0 y \c I y;

  invf_edges_below x :
       (reachable (has_edge G) source x
        /\ L x <= new_level)
    \/ enough_edges_below G L x;
}.

Hint Resolve invf_trav.

(******************************************************************************)
(* Auxiliary definitions for the termination argument: the function terminates
   because it consumes the stack, or decreases the number of nodes below the new
   level (and there is a finite number of nodes). *)

Definition nodes_below G L (l: int): set node :=
  \set{ x \in nodes G | L x < l }.

Lemma finite_nodes_below : forall G L l, finite (nodes_below G L l).
Proof.
  eauto using finite_incl, comprehension_incl, finite_graph.
Qed.

Lemma nodes_below_fupdate : forall G L x l,
  L x < l ->
  nodes_below G (fupdate L x l) l = nodes_below G L l \-- x.
Proof.
  intros. unfold nodes_below. rew_set. intro z.
  splits; intros HH; rew_set in *.
  - rewrite fupdate_eq in HH. case_if~. false. math.
  - unpack; fupdate_case.
Qed.

(******************************************************************************)
(* Auxiliary definitions for the complexity analysis in the case where the
   algorithm detects a cycle. *)

Definition edges_unvisited G L new_level :=
  set_st (fun '(x, y) => has_edge G x y /\ L x < new_level).

Lemma edges_unvisited_edges: forall G L new_level,
  edges_unvisited G L new_level \c edges G.
Proof.
  intros. unfold edges_unvisited. rew_set. intros [? ?]. rew_set. tauto.
Qed.

(* TODO: cleanup this mess *)
Lemma edges_unvisited_fupdate : forall G L x new_level,
  L x < new_level ->
  card (edges_unvisited G (fupdate L x new_level) new_level) + card (out_edges G x) =
  card (edges_unvisited G L new_level).
Proof.
  introv HLx.
  rewrite -plus_nat_eq_plus_int.
  apply eq_int_of_eq_nat.
  assert (card (out_edges G x) = card (set_st (fun '(x', y) => has_edge G x' y /\ x = x'))) as ->.
  { etransitivity.
    { symmetry. apply injective_image_card with (f := (fun y => (x, y))).
      { congruence. } eapply finite_incl; [| eapply (finite_graph G)]. unfold out_edges. rew_set. intro.
      rew_set. autos~. }
    { fequal. apply double_inclusion.
      { rew_set. intro. rew_set. unfold LibFun.image. rew_set. intros [? [? ?]]. subst. autos~. }
      { rew_set. intros [? ?]. rew_set. unfold LibFun.image. rew_set. intros [? ?]. subst.
        eexists. splits~. autos~. } } }

  rewrite -card_disjoint_union.
  { eapply finite_incl. apply edges_unvisited_edges. apply finite_graph_edges. }
  { eapply finite_incl; [| eapply (finite_graph_edges G)]. unfold edges_unvisited. rew_set. intros [? ?].
    rew_set. tauto. }
  { unfold edges_unvisited. rew_set. intros [? ?]. rew_set. intros [? ?] [? ?]. subst.
    match goal with h: _ |- _ => fupdate_case_in h end. math. }

  fequal. apply double_inclusion.
  { rew_set. intros [? ?]. unfold edges_unvisited. rew_set. intros H.
    fupdate_case_in H; branches; unpack; subst; splits~. }
  { rew_set. intros [? ?]. unfold edges_unvisited. rew_set. intros [? ?].
    fupdate_case. }
Qed.

Lemma edges_unvisited_fupdate_sub : forall G L x new_level,
  L x < new_level ->
  nat_to_Z (card (edges_unvisited G (fupdate L x new_level) new_level)) =
  card (edges_unvisited G L new_level) - card (out_edges G x).
Proof. intros. forwards~: edges_unvisited_fupdate G L x new_level. Qed.

(******************************************************************************)

Hint Resolve noduplicates_cons_tail noduplicates_cons_nomem.

Lemma incoming_level_as_set : forall G L y,
  incoming_level G L y = \set{ x | incoming_level G L y x }.
Proof. intros. reflexivity. Qed.

Lemma incoming_level_incl : forall G L L' x,
  (forall z, L z = L x -> L' z = L' x) ->
  (incoming_level G L x : set node) \c incoming_level G L' x.
Proof.
  introv HH.
  rewrite incoming_level_as_set. rew_set. intros x' Hx'. rew_set in Hx'.
  rewrite incoming_level_as_set. rew_set. unfold incoming_level in Hx' |- *.
  splits~.
Qed.

Lemma invf_incoming_above_level : forall G L0 L M I0 I new_level source target visited visited_edge stack processing y,
  new_level <= L y ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack processing ->
  incoming_partial G L visited_edge I y.
Proof.
  introv Hy HI.
  tests: (y \in visited).
  { applys~ invf_incoming_visited. }
  { split.
    { rewrites~ (>>invf_incoming_notvisited HI y). rewrites~ (>>invf_incoming0 HI).
      apply incoming_level_incl. intros x Hx.
      rewrites~ (>> invf_notvisited_level HI y). rewrite <-Hx.
      forwards~ [?|?]: invf_level_increases HI x.
      forwards~: invf_notvisited_level. }
    { intros x Hx1 Hx2 Hedge.
      forwards~: Traversal.Inv_visited_edges_visited HI x y. tauto. } }
Qed.

Lemma incoming_partial_unrelated_I : forall G L I visited_edge x y y' I'y',
  y <> y' ->
  incoming_partial G L visited_edge I y ->
  incoming_partial G L visited_edge (fupdate I y' I'y') y.
Proof.
  introv ? (HI1&HI2). split.
  { revert HI1. rewrite incoming_level_as_set. rew_set.
    unfold fupdate_add. fupdate_case. }
  { intros z Hz1 Hz2. fupdate_case_in Hz2. }
Qed.

Lemma incoming_partial_unrelated_ve : forall G L I visited_edge x y y',
  y <> y' ->
  incoming_partial G L visited_edge I y ->
  incoming_partial G L (visited_edge \u '{(x, y')}) I y.
Proof.
  introv ? (HI1&HI2). splits~.
  { intros z Hz1 Hz2. rew_set. rew_logic. splits~. congruence. }
Qed.

Lemma set_cons_incl : forall A (s1 s2 : set A) (x:A),
  s1 \c s2 ->
  x \in s2 ->
  s1 \u \{x} \c s2.
Proof.
  introv H1 H2.
  rew_set in *. intro z. rew_set. specializes H1 z. intros [?|?]; subst; tauto.
Qed.

Lemma incoming_partial_add_edge : forall G L I visited_edge x y y',
  has_edge G x y ->
  L x = L y ->
  incoming_partial G L visited_edge I y ->
  incoming_partial G L (visited_edge \u '{(x, y)}) (fupdate_add I y x) y.
Proof.
  introv ? ? (HI1&HI2). split.
  { unfold fupdate_add. fupdate_case. applys~ set_cons_incl. split~. }
  { intros z Hz1 Hz2. unfold fupdate_add in Hz2. fupdate_case_in Hz2.
    rew_set in Hz2. rew_logic in Hz2. destruct Hz2 as (Hz2&?).
    forwards~: HI2. rew_set. rew_logic. splits~. congruence. }
Qed.

Lemma incoming_partial_add_edge_notincoming : forall G L I visited_edge x y,
  has_edge G x y ->
  L x < L y ->
  incoming_partial G L visited_edge I y ->
  incoming_partial G L (visited_edge \u '{(x, y)}) I y.
Proof.
  introv ? ? (HI1&HI2). splits~.
  intros z Hz1 Hz2. rew_set. rew_logic. splits~. unfold incoming_level in Hz1.
  unpack. injection. intros ->. math.
Qed.

Lemma incoming_partial_init_edge : forall G L I new_level visited_edge x y,
  has_edge G x y ->
  L x = new_level ->
  L y < new_level ->
  (forall z, ~ (z, y) \in visited_edge) ->
  incoming_partial G (fupdate L y new_level) (visited_edge \u '{(x, y)})
    (fupdate I y '{x}) y.
Proof.
  introv ? ? Hedge. split.
  { fupdate_case. apply single_incl_r. split~. repeat fupdate_case. }
  { intros z Hz. fupdate_case. rew_set. rew_logic.
    intro. splits~. congruence. }
Qed.

Lemma incoming_partial_bump_unrelated_level : forall G L I new_level visited_edge y y',
  L y < new_level ->
  new_level <= L y' ->
  y <> y' ->
  ~ (y, y') \in visited_edge ->
  incoming_partial G L visited_edge I y' ->
  incoming_partial G (fupdate L y new_level) visited_edge I y'.
Proof.
  introv ? ? ? (HI1&HI2). split.
  { eapply incl_trans; [typeclass | apply HI1 |]. (* XX *)
    apply incoming_level_incl. intros. repeat fupdate_case. substs~. }
  { intros z Hz ? ?.
    destruct Hz as (?&Hz). fupdate_case_in Hz; fupdate_case_in Hz.
    applys~ HI2. unfolds~. }
Qed.

Lemma enough_edges_below_bump_level_notreachable: forall G L source new_level y z,
  L y < new_level ->
  reachable (has_edge G) source y ->
  ~ reachable (has_edge G) source z ->
  enough_edges_below G L z ->
  enough_edges_below G (fupdate L y new_level) z.
Proof.
  introv HLy HRy HRz HEz.
  intros Hz. fupdate_case_in Hz. fupdate_case.
  transitivity (card (coacc_edges_at_level G L (L z - 1) z)); autos.
  applys~ card_le_of_incl'. applys~ coacc_edges_at_level_new_levels.
  intros u Huz Hu. fupdate_case. substs~. false.
  forwards~: rtclosure_trans y source z.
Qed.

Lemma enough_edges_below_bump_level_abovelevel: forall G L new_level y z,
  L y < new_level ->
  new_level < L z ->
  enough_edges_below G L z ->
  enough_edges_below G (fupdate L y new_level) z.
Proof.
  introv HLy HLz HEz.
  intros Hz. fupdate_case_in Hz. now substs~. fupdate_case.
  transitivity (card (coacc_edges_at_level G L (L z - 1) z)); autos.
  applys~ card_le_of_incl'. applys~ coacc_edges_at_level_new_levels.
  intros u Huz Hu. fupdate_case. substs~.
Qed.

(* XX ? *)
(* Hint Resolve incl_refl. *)

Lemma invf_already_at_level :
  forall G L0 L M I0 I new_level source target visited visited_edge stack x y ys,
  x \in visited ->
  ~ y \in target ->
  L0 x < new_level ->
  has_edge G x y ->
  L y = new_level ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack ((x,y) :: ys) ->
  invf G L0 L M I0 (fupdate_add I y x) new_level source target
    (visited \u \{y}) (visited_edge \u \{(x,y)}) stack ys.
Proof.
  introv Hx HTy HL0x Hxy Hy HI.
  constructor; try now apply HI.
  { tests: (y \in visited).
    { equates 4. applys~ Traversal.Inv_visit_edge_stop_visited.
      rew_set. intro. rew_set. split; try tauto. intros [?|?]; subst; tauto. }
    { applys~ Traversal.Inv_visit_edge_stop_noedge. intros y' [? ?].
      forwards~: invf_notvisited_level HI y. math. } }
  { intros z Hz. rew_set in Hz. branches; [ now applys~ HI | subst z ].
    math. }
  { intros z Hz. rew_set in Hz. rew_logic in Hz. unpack.
    applys~ HI. }
  { intro y'. rew_set. rew_logic. unfold fupdate_add. fupdate_case. now tauto.
    intros (? & _). forwards~ ->: invf_incoming_notvisited HI y'. tauto. }
  { intros y'. rew_set. intro Hy'.
    destruct (or_inv_classic_r Hy') as [->|(?&?)]; clear Hy'.
    { assert (HH: new_level <= L y) by autos. (* XX *)
      forwards HLy: invf_incoming_above_level HH HI.
      applys~ incoming_partial_add_edge.
      (* clear Hxy. clear HH. clear HLy. clear HTy.  *)
      forwards~ [?|?]: invf_level_increases HI x.
      forwards~: invf_visited_level HI x. (* lemma instead of the 2 forwards? *) }
    { forwards~: invf_incoming_visited HI y'.
      applys~ incoming_partial_unrelated_ve incoming_partial_unrelated_I. } }
  { intros y' Hy'.
    eapply incl_trans; [typeclass|applys~ invf_incoming_monotonic_above_level HI y'|].
    unfold fupdate_add. fupdate_case; [subst y'; applys incl_union_l |]; apply incl_refl. }
Qed.

Lemma invf_bump_lower_level :
  forall G L0 L M I0 I new_level source target visited visited_edge stack x y ys,
  x \in visited ->
  ~ y \in target ->
  L0 x < new_level ->
  has_edge G x y ->
  L y < new_level ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack ((x,y) :: ys) ->
  invf G L0 (fupdate L y new_level) M I0 (fupdate I y \{x}) new_level source target
    (visited \u \{y}) (visited_edge \u \{(x,y)}) (y :: stack) ys.
Proof.
  introv Hx HTy HL0x Hxy Hy HI.
  constructor; try solve[apply HI].
  { applys~ Traversal.Inv_visit_edge_continue. intros ?.
    forwards~: invf_visited_level. math. }
  { intros z Hz. rew_set in Hz. fupdate_case.
    branches; [now applys~ HI | subst z]. false~. }
  { intros z Hz. rew_set in Hz. rew_logic in Hz. unpack.
    fupdate_case. applys~ HI. }
  { intros z. fupdate_case.
    { subst z. forwards~ [<-|?]: invf_level_increases HI y. }
    { applys~ HI. } }
  { rew_listx. repeat splits~.
    { fupdate_case. }
    { forwards~ [?|?]: invf_level_increases HI y. }
    { eapply Forall_pred_incl.
      applys Forall_combine (Traversal.Inv_stack (invf_trav HI)) (invf_stack HI).
      intros ? ?. unpack. fupdate_case. } }
  { fupdate_case. apply~ HI. }
  { intro y'. rew_set. rew_logic. intros (Hy'&?). intro z.
    fupdate_case. forwards~ ->: invf_incoming_notvisited HI y'. tauto. }
  { intro y'. rew_set. intro Hy'.
    destruct (or_inv_classic_r Hy') as [->|(?&?)]; clear Hy'.
    { applys~ incoming_partial_init_edge.
      { forwards~ [?|?]: invf_level_increases HI x.
        forwards~: invf_visited_level HI x. (* lemma *) }
      { intros z Hz.
        forwards~ (?&?): Traversal.Inv_visited_edges_visited HI.
        forwards~: invf_visited_level HI y. math. } }
    { forwards~: invf_incoming_visited HI y'.
      applys~ incoming_partial_unrelated_I incoming_partial_unrelated_ve.
      applys~ incoming_partial_bump_unrelated_level.
      { applys~ invf_visited_level HI y'. }
      { intro Hyy'.
        forwards~ (?&?): Traversal.Inv_visited_edges_visited HI Hyy'.
        forwards~: invf_visited_level HI y. math. } } } (* blerg *)
  { intros y' Hy'. forwards~: invf_incoming_monotonic_above_level.
    eapply incl_trans;[typeclass|apply H|].
    rew_set. intro z. fupdate_case. subst y'.
    false. forwards~ [?|?]: invf_level_increases HI y; math. }
  { intros z. forwards: invf_edges_below HI z.
    destruct (or_inv_classic_l H) as [(?&?)| (H1 & H2)]; clear H.
    { left. splits~. fupdate_case. }
    { rew_logic in H1. branches H1.
      { right. applys~ enough_edges_below_bump_level_notreachable.
        applys~ rtclosure_r x.
        forwards~: Traversal.Inv_visited_reachable HI x.
        applys~ covariant_rtclosure. rel_crush. }
      { fupdate_case. { subst. false~. }
        right. applys~ enough_edges_below_bump_level_abovelevel. } } }
Qed.

Lemma invf_skip_higher_level :
  forall G L0 L M I0 I new_level source target visited visited_edge stack x y ys,
  x \in visited ->
  ~ y \in target ->
  L0 x < new_level ->
  has_edge G x y ->
  L y > new_level ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack ((x,y) :: ys) ->
  invf G L0 L M I0 I new_level source target (visited \u \{y}) (visited_edge \u \{(x,y)}) stack ys.
Proof.
  introv Hx HTy HL0x Hxy Hy HI.
  constructor; try now apply HI.
  { applys~ Traversal.Inv_visit_edge_stop_noedge. intros y' [? ?].
    forwards~ [?|?]: invf_level_increases HI y; math. }
  { intros z Hz. rew_set in Hz. branches; [now applys~ HI | subst z].
    math. }
  { intros z Hz. rew_set in Hz. rew_logic in Hz. unpack. applys~ HI. }
  { intro y'. rew_set. rew_logic. intros (?&?). intro z.
    forwards~ ->: invf_incoming_notvisited HI y'. tauto. }
  { intro y'. rew_set. intro Hy'.
    destruct (or_inv_classic_r Hy') as [->|(?&?)]; clear Hy'.
    { assert (HH: new_level <= L y) by autos.
      forwards~: invf_incoming_above_level HH HI. (* XX *)
      applys~ incoming_partial_add_edge_notincoming.
      forwards~ [?|?]: invf_level_increases HI x. (* lemma *)}
    { applys~ incoming_partial_unrelated_ve. applys~ invf_incoming_visited. } }
Qed.

Lemma invf_stack_pop :
  forall G L0 L M I0 I new_level source target visited visited_edge stack x ys,
  to_set ys = out_edges G x ->
  noduplicates ys ->
  invf G L0 L M I0 I new_level source target visited visited_edge (x :: stack) nil ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack (mkedges x ys).
Proof.
  introv Hys NDys HI.
  constructor; try now apply HI.
  { applys~ Traversal.Inv_stack_pop.
    rewrite Hys. rew_set. intro y.
    (* XX *)
    enough (y \in out_edges G x <-> edge_to_upd G L0 new_level x y) by assumption.
    unfold edge_to_upd. rewrite out_edges_has_edge. split; intro H; try tauto.
    splits~. forwards~ [? ?]: Forall_cons_inv (invf_stack HI). }
  { forwards~: invf_stack HI. rew_listx in *. tauto. }
Qed.

Lemma invf_complete0 : forall G L0 L M I0 I new_level source target visited visited_edge,
  invf G L0 L M I0 I new_level source target visited visited_edge nil nil ->
     levels_pseudotopo G L
  /\ I = incoming_level G L
  /\ (forall t, reachable (edge_to_upd G L0 new_level) source t ->
                t \in visited).
Proof.
  introv HI. splits.
  { unfold levels_pseudotopo. intros x y Hxy.
    forwards~ HL0: invf_levels_pseudotopo HI x y.
    forwards~ [->|(Ix1&Ix2)]: invf_level_increases HI x.
    { forwards~ [?|?]: invf_level_increases HI y. }
    { rewrite Ix2 in Ix1.
      forwards~ [Ey|(Iy1&Iy2)]: invf_level_increases HI y;[].
      rewrite <-Ey in *.
      tests: (x \in visited).
      { forwards~: Traversal.Inv_visited_edge HI x y.
        rew_listx in *. branchx; try (now false);[].
        forwards~: invf_visited_level HI y. applys~ HI. }
      { forwards~: invf_notvisited_level HI x. } } }
  { apply fun_ext_1. intro y.
    tests: (y \in visited).
    { forwards~ (IP1 & IP2): invf_incoming_visited HI y.
      applys~ double_inclusion IP1. rewrite incoming_level_as_set. rew_set.
      intro x. rew_set. intro Hx. specializes IP2 Hx.
      lets IP2': contrapose_inv IP2. clear IP2.
      destruct Hx as (?&Hx).

      tests: (x \in visited).
      { tests: (L0 x < new_level).
        { forwards~: Traversal.Inv_visited_edge HI x y.
          rew_listx in *. branchx; tauto. }
        { assert (new_level <= L0 x) by math. clear C1.
          forwards~ [HLx|?]: invf_level_increases HI x; [| false; math].
          forwards~ [?|?]: invf_level_increases HI y; cycle 1.
          { forwards~: invf_levels_pseudotopo HI x y. math. }
          forwards~ Hmon: invf_incoming_monotonic_above_level HI y.
          rew_set in Hmon. specializes Hmon x.
          apply Hmon. rewrites~ (>>invf_incoming0 HI).
          rewrite incoming_level_as_set. rew_set. unfolds~. } }

      { forwards~ HL0x: invf_notvisited_level HI x.
        forwards~ HLy: invf_visited_level HI y.
        assert (new_level <= L0 y).
        { forwards~: invf_levels_pseudotopo HI x y. }
        forwards~ Hmon: invf_incoming_monotonic_above_level HI y.
        rew_set in Hmon. specializes Hmon x.
        apply Hmon. rewrites~ (>>invf_incoming0 HI).
        rewrite incoming_level_as_set. rew_set. unfolds~. splits~.
        forwards~ [?|?]: invf_level_increases HI x.
        forwards~ [?|?]: invf_level_increases HI y. } }

    (* ~ y \in visited *)
    { rewrites~ (>>invf_incoming_notvisited HI). rewrites~ (>>invf_incoming0 HI).
      rew_set. intro x. split; intro Hx.
      { rewrite incoming_level_as_set in Hx |- *. rew_set in *.
        unfold incoming_level in *. destruct Hx as (?&Hx). split~.
        rewrites~ (>> invf_notvisited_level HI y). rewrite <-Hx.

        forwards~ [?|(?&?)]: invf_level_increases HI x;[]. false.
        assert (~ x \in visited).
        { intro. forwards~ HH: Traversal.Inv_visited_edge HI x y.
          rew_listx in HH. branchx; try tauto; [].
          forwards~: Traversal.Inv_visited_edges_visited. tauto. }
        forwards~: invf_notvisited_level HI x. math. }
      { rewrite incoming_level_as_set in Hx |- *. rew_set in *.
        unfold incoming_level in *. destruct Hx as (?&Hx). split~.
        rewrites~ (>> invf_notvisited_level HI y) in Hx. rewrite <-Hx.

        (* copy/paste from previous case *)
        forwards~ [?|(?&?)]: invf_level_increases HI x;[]. false.
        assert (~ x \in visited).
        { intro. forwards~ HH: Traversal.Inv_visited_edge HI x y. rew_listx in HH.
          branchx; autos~;[]. forwards~: Traversal.Inv_visited_edges_visited. tauto. }
        forwards~: invf_notvisited_level HI x. math. } } }

  { applys~ Traversal.Inv_complete. }
Qed.

Lemma invf_complete_edges_below : forall G L0 L M I0 I new_level source target visited visited_edge,
  L source = new_level ->
  invf G L0 L M I0 I new_level source target visited visited_edge nil nil ->
  (forall x,    (reachable (has_edge G) source x /\ L x = new_level)
             \/ enough_edges_below G L x).
Proof.
  introv HLsource HInv. intros x.
  forwards~ [[HRx ?]|?]: invf_edges_below HInv x.
  tests: (L x = new_level); [ now autos~ | false ].
  forwards~ (HL & HI & HR): invf_complete0 HInv.
  forwards~: pseudotopo_reachable HL HRx.
Qed.

(******************************************************************************)

Definition marked M m : set node :=
  \set{ x | M x = m }.

Definition stack_potential G stack :=
  LibList.fold (LibMonoid.monoid_make Zplus 0)
    (fun x => 2 * card (out_edges G x) + 1) stack.

Lemma stack_potential_nonneg : forall G stack,
  0 <= stack_potential G stack.
Proof.
  unfold stack_potential. induction stack as [|x stack' HI].
  { rewrite LibList.fold_nil. reflexivity. }
  { rewrite LibList.fold_cons. simpl. rewrite~ <-HI. }
Qed.

Lemma stack_potential_cons : forall G x stack,
  stack_potential G (x :: stack) =
  2 * card (out_edges G x) + 1 + stack_potential G stack.
Proof. intros. reflexivity. Qed.

Lemma stack_potential_nil : forall G,
  stack_potential G nil = 0.
Proof. intros. reflexivity. Qed.

Definition pot_inv G L new_level leftover_credits :=
     card (edges_unvisited G L new_level)
     <= potential G L + card (edges G) + leftover_credits
  /\ 0 <= leftover_credits.

Ltac xbreakcontinue_nosimpl :=
  let b := fresh in
  let H := fresh in
  xapp; intros [? b]; xpull; intros [-> H];
  first [ rewrite <-isTrue_eq_false_eq, isTrue_istrue in H
        | rewrite istrue_eq_eq_true in H ];
  subst b.

Definition visit_forward_spec :
  sigT (fun (potential_cst : Z) =>
  (0 <= potential_cst) *
  spec1 [cost] (
    forall g G L0 L M I0 I,
    forall (new_level: int) (source: node)
           (m: mark) (stack: list node) (visited: set node) (visited_edge: set (node * node)),
    forall leftover_credits,
    invf G L0 L M I0 I new_level source (marked M m) visited visited_edge stack nil ->
    pot_inv G L new_level leftover_credits ->
    app visit_forward [g new_level m stack]
      PRE (\$ cost tt \*
           \$ (potential_cst * stack_potential G stack) \*
           \$ (2 * potential_cst * potential G L) \*
           \$ (2 * potential_cst * card (edges G)) \*
           \$ (2 * potential_cst * leftover_credits) \*
           IsRawGraph g G L M I)
      POST (fun (res: forward_traversal_result_) =>
        Hexists L' I', IsRawGraph g G L' M I' \*
        (match res with
         | ForwardCyclic => \[]
         | ForwardCompleted =>
           \$ (2 * potential_cst * potential G L') \*
           \$ (2 * potential_cst * card (edges G))
         end) \*
        \[
          (forall x, L' x = L0 x \/ (L0 x < L' x /\ L' x = new_level)) /\
          (L' source = new_level) /\
          (forall x, L' x = L0 x \/ reachable (has_edge G) source x) /\
          match res with
           | ForwardCyclic =>
             exists t, M t = m /\
                       reachable (edge_to_upd G L0 new_level) source t
           | ForwardCompleted =>
             levels_pseudotopo G L' /\
             I' = incoming_level G L' /\
             (forall x,    (reachable (has_edge G) source x /\ L' x = new_level)
                        \/ enough_edges_below G L' x) /\
             (forall x, x \notin nodes G -> L' x = L0 x) /\
             (forall t, reachable (edge_to_upd G L0 new_level) source t ->
                        M t <> m)
           end ])))%type.
Proof.
  begin defer assuming potential_cst stop_cost in _g. exists potential_cst.
  let t := type of stop_cost in unify t int.
  defer Ha: (0 <= potential_cst). split; [ apply Ha |].
  begin defer assuming costf in gcost.
  xspecO (fun (_:unit) => costf). defer Hcost: (0 <= costf).
  introv. sets_eq measure: (card (nodes_below G L new_level) + length stack).
  gen L M I visited visited_edge stack leftover_credits. induction_wf IH: (downto 0) measure; hide IH.
  introv -> HInv Hpotinv.
  xcf. weaken costf. xpay. xmatch_no_intros.
  { (* the stack is empty, we are done. *)
    intros ->. xrets~.
    rewrite -stack_potential_nonneg //.
    unfold pot_inv in *. math_nia.
    forwards~: invf_complete0. unpack. splits~.
    { now applys~ invf_level_increases. }
    { now applys~ invf_level_source. }
    { intros x. forwards~ [?|[? ?]]: invf_level_increases HInv x.
      tests~: (x \in visited); [| now forwards~: invf_notvisited_level].
      right. forwards~: Traversal.Inv_visited_reachable.
      applys~ covariant_rtclosure. rel_crush. }
    { applys~ invf_complete_edges_below. applys~ invf_level_source. }
    { intros x Hx. applys~ invf_notvisited_level. }
    { intros t Rt Mt. forwards~ HT: Traversal.Inv_target.
      rew_set in HT. applys~ (>>HT t Mt). } }

  xcleanpat. intros x stack' ->.
  xapp~ as ys. intros [ys_nodup Hys].

  xfun as foldf. hide Sfoldf.

  (* TODO: lemma? *)
  assert (L0 x < new_level).
  { forwards~: invf_stack __. rew_listx~ in *. }

  pose (cred_inv := fun (ys stack: list node) L continue =>
    (potential_cst + (* kept for paying the recursive call afterwards *)
     2 * potential_cst * length ys +
     potential_cst * stack_potential G stack +
     2 * potential_cst * potential G L +
     2 * potential_cst * card (edges G) +
     if continue then stop_cost else 0)).

  assert (Hcredys: forall y ys stack L,
    cred_inv (y :: ys) stack L true =
    2 * potential_cst + cred_inv ys stack L true).
  { intros. rewrite /cred_inv length_cons. by pols. }

  assert (Hcredbump: forall y ys stack L',
    L' y < new_level ->
    cred_inv ys (y :: stack) (fupdate L' y new_level) true =
    potential_cst + cred_inv ys stack L' true
    - 2 * potential_cst * deltap G L' y (L' y + 1) new_level).
  { intros. rewrite /cred_inv stack_potential_cons. pols.
    rewrite potential_bump_levels_sub; math_lia. }

  assert (Hcredstop: forall ys stack L,
    cred_inv ys stack L true = cred_inv ys stack L false + stop_cost).
  { intros. rewrite /cred_inv. by pols. }

  (* Loop invariant for fold *)
  xlet as [stack'' continue].

  (* erewrite credits_split_eq. (* FIXME *) *)
  (* xapp_spec~ (spec ifold_remaining_spec) (* FIXME *) *)
  xapply (>> (spec ifold_remaining_spec)
    (fun (ys': list node) (stack'': list node) (continue: bool) =>
      Hexists L' I' visited visited_edge ys'', Hexists leftover,
      IsRawGraph g G L' M I' \*
      \$ cred_inv ys'' stack'' L' continue \*
      \$ (2 * potential_cst * leftover) \*
      \[ invf G L0 L' M I0 I' new_level source (marked M m) visited visited_edge stack'' (mkedges x ys'')
         /\ (if continue then ys'' = ys' else True)
         /\ x \in visited
         /\ (if continue then True else
               exists t, M t = m /\
               reachable (edge_to_upd G L0 new_level) source t)
         /\ (card (nodes_below G L' new_level) + length stack'' <=
             card (nodes_below G L new_level) + length stack')
         /\ pot_inv G L' new_level leftover
    ])).

  (* body of the loop *)
  { intros y ys' stack'' Hys'. xpull.
    intros L' I' visited' visited_edge' ys'' leftover (Hinv&->&Hxv&Hstop&Hcard&Hpot&Hleft).
    unfold ccai_normal.
    (* TODO: uconstr *) weaken (cred_inv (y::ys') stack'' L' true). xapp. xpay.
    xapps~. xapps~. xif.
    { (* we found a cycle; stop the traversal *)
      xbreakcontinue_nosimpl.
      hsimpl leftover. piggybank: *rhs. splits~;[|].
      { exists y. splits~. apply rtclosure_r with x. now applys~ Hinv. unfolds~. }
      { split~. } }

    assert (~ y \in (marked M m)). { unfold marked. rew_set. autos. }
    xapps~. xif_guard as CC.
    { (* L' y < new_level *)
      xapps~. xapps~.
      xbreakcontinue_nosimpl.
      set delta := deltap G L' y (L' y + 1) new_level.
      assert (0 <= delta) by apply~ deltap_nonneg.
      hsimpl (leftover + delta); hsimpl_hint_remove tt.
      rewrite (Z.mul_add_distr_l _ leftover) credits_split_eq. hsimpl.
      (* FIXME *) piggybank: *rhs.
      (* xcontinue~. *) (* FIXME *)
      split. now apply~ invf_bump_lower_level.
      rew_set. rew_listx. (*splits~;[|].*) splits~.
      { rewrite~ nodes_below_fupdate. rewrite~ card_diff_single'.
        { apply finite_nodes_below. }
        { unfold nodes_below. rew_set. splits~. } }
      { split; [| math]. rewrite~ potential_bump_levels_sub.
        apply Zplus_le_reg_r with (p := card (out_edges G y)). ring_simplify.
        rewrite~ edges_unvisited_fupdate. } }

    xrets~. xif_guard as CC2.
    { (* L' y = new_level *)
      xapps~.
      xbreakcontinue_nosimpl.
      hsimpl leftover; hsimpl_hint_remove tt. hsimpl.
      piggybank: *rhs.
      (*xcontinue~. *)
      split. now apply~ invf_already_at_level.
      rew_set. (*tauto.*) splits~. split; math.
    }
    { (* L' y > new_level *)
      asserts~: (L' y > new_level).
      xbreakcontinue_nosimpl.
      hsimpl leftover; hsimpl_hint_remove tt. hsimpl.
      piggybank: *rhs.
      (*xcontinue~. *)split. now apply~ invf_skip_higher_level.
      rew_set. (*tauto.*) splits~. split; math.
    }

    repeat case_if; repeat case_max.
    { rewrite Hcredys Hcredbump //. pols. defer in _g. }
    { rewrite Hcredstop. pols. defer in _g. }
    { rewrite Hcredys. pols. defer in _g. }
    { rewrite Hcredstop. pols. deferred in _g; by auto. }
    { rewrite Hcredys. pols. defer in _g. }
    { rewrite Hcredstop. pols. deferred in _g; by auto. } }

  (* ifold pourrait couter 0, ou plutôt le stop pourrait couter 0 *)
  (* est-ce que le set est vraiment nécessaire, ou est-ce que l'identité opaque suffit pour éviter d'être instancié par rewrite *)
  { hsimpl leftover_credits. piggybank+ (cost ifold_remaining_spec _). piggybank: *. rewrite <-Z.le_sub_le_add_l.
    rewrite /cred_inv stack_potential_cons. pols.
    rewrite length_eq. erewrite -> (@length_to_set_noduplicates _ ys) by eassumption.
    pols. piggybank: * done. (*}*)

  (* entering the loop *)
  (*{*) split. now applys~ invf_stack_pop. splits~.
  }

  (* the rest of the program. *)
  xpull. intros ys' L' I' visited' visited_edge' ys'' leftover (Hinv'&?&?&?&?&Hpot&Hleft) Hcontinue.
  xmatch;[]. xif.
  { (* ForwardCyclic *)
    case_if~;[].
    rewrite (star_assoc (\$ _) (\$ _)) -credits_split_eq.
    xrets~.
    { rewrite le_zarith. unfold cred_inv.
      rewrite Z.add_0_r. polf. apply Z.mul_nonneg_nonneg. now deferred.
      forwards~: stack_potential_nonneg G stack''. }

    splits~.
    now apply~ invf_level_increases.
    now applys~ invf_level_source.
    { intros x'. forwards~ [?|[? ?]]: invf_level_increases Hinv' x'.
      tests~: (x' \in visited'); [| now forwards~: invf_notvisited_level].
      right. forwards~: Traversal.Inv_visited_reachable.
      applys~ covariant_rtclosure. rel_crush. (* TODO: lemma *)} }

  case_if~;[]. subst ys'' ys'.
  (* Tail-recursive call. *)
  xapp~ Hinv'. (* FIXME?: super slow *)
  now rew_list~.
  split~.
  { piggybank: *0. rewrite /cred_inv length_nil. pols. defer in gcost. }
  hsimpl~; piggybank: *0.

  { repeat case_max; pols. (*hmm*)
    defer in gcost.
    defer in gcost.
    deferred in gcost; by auto.
    deferred in gcost; by auto.
    deferred in gcost; by auto. }
  { intros _. deferred in gcost; math. }
  { Monotonic.monotonic. }
  { Dominated.dominated. }
  end defer.

  elia_core. defer. math_lia.
  end defer.

  Require Import BigO.BigEnough.
  exists_big potential_cst Z.
  exists_big stop_cost Z.
  repeat split. big. big. big.
  assert (0 <= potential_cst) by big.
  match goal with |- ?x <= _ => enough (x <= potential_cst) by math_lia end.
  big.
  assert (0 <= potential_cst) by big.
  match goal with |- ?x <= _ => enough (x <= potential_cst) by math_lia end.
  big.
  assert (0 <= potential_cst) by big. assert (0 <= stop_cost) by big. math.
  assert (1 <= potential_cst) by big. assert (1 <= stop_cost) by big. math.
  pols. apply Zplus_le_reg_r with potential_cst. pols. big.
  match goal with |- Big.closed ?i =>
    instantiate (1 := 0) in (Value of i);
    exists i; reflexivity
  end.
  match goal with |- Big.closed ?i =>
    instantiate (1 := 0) in (Value of i);
    exists i; reflexivity
  end.
Qed.

Definition potential_cst : Z := projT1 visit_forward_spec.
Definition potential_cst_nonneg : 0 <= potential_cst := fst (projT2 visit_forward_spec).
Definition visit_forward_specO := snd (projT2 visit_forward_spec).

(******************************************************************************)
(* At this point, we can define the potential function for the whole graph,
   since only [forward_traversal] uses it. *)

Definition ϕ G L :=
  2 * potential_cst * potential G L +
  2 * potential_cst * card (edges G).

Lemma ϕ_nonneg : forall G L I,
  Inv G L I ->
  0 <= ϕ G L.
Proof.
  intros. unfold ϕ. forwards~: Inv_potential_nonneg. lets: potential_cst_nonneg.
  math_nia.
Qed.

(******************************************************************************)

Lemma invf_init : forall G L M I w new_w_level m,
  w \in nodes G ->
  M w <> m ->
  L w < new_w_level ->
  Inv G L I ->
  invf G L (fupdate L w new_w_level) M I (fupdate I w \{})
       new_w_level w (marked M m) \{w} \{} (w :: nil) nil.
Proof.
  introv Nw Tw Hw HI.
  constructor.
  { apply~ Traversal.Inv_init. intros x' y' [? ?]. splits~. }
  { intros. rew_set in *. subst x. fupdate_case. }
  { intros. fupdate_case. }
  { intros. fupdate_case. substs~. }
  { rew_listx. rew_set. repeat splits~. fupdate_case. }
  { fupdate_case. }
  { apply HI. }
  { apply HI. }
  { intro y. rew_set. intros. fupdate_case. tauto. }
  { intro y. rew_set. intros ->. split.
    { fupdate_case. apply empty_incl. }
    { intros. intro HH. rew_set in HH. tauto. } }
  { intros. fupdate_case. subst y. math. apply incl_refl. }
  { intros x. forwards HEx: Inv_edges_below HI x.
    apply or_classic_r. rew_logic. intros [HR|HLx].
    { applys~ enough_edges_below_bump_level_notreachable. apply rtclosure_refl. }
    { applys~ enough_edges_below_bump_level_abovelevel. fupdate_case_in HLx. } }
Qed.

Lemma reachable_edge_to_upd_below : forall G L new_level x y,
  levels_pseudotopo G L ->
  L x < new_level ->
  L y < new_level ->
  reachable (has_edge G) x y ->
  reachable (edge_to_upd G L new_level) x y.
Proof.
  introv LP Lx Ly.
  lets: ltac_mark. induction 1 using rtclosure_ind_l; gen_until_mark.
  { apply rtclosure_refl. }
  { intros y Hxy Ryz Hind.
    forwards~: LP x y.
    forwards~: pseudotopo_reachable y z.
    forwards~: Hind. applys~ rtclosure_l. }
Qed.

Definition forward_traversal_spec :
  spec1 [cost] (
    forall g G L M I (w: node) (new_w_level: int) (visited_backward: mark),
    w \in nodes G ->
    L w < new_w_level ->
    M w <> visited_backward ->
    app forward_traversal [g w new_w_level visited_backward]
      PRE (\$ cost tt \*
           \$ ϕ G L \*
           IsRawGraph g G L M I \*
           \[ Inv G L I ])
      POST (fun (res: forward_traversal_result_) =>
        Hexists L' I', IsRawGraph g G L' M I' \*
        \[ L' w = new_w_level /\
           (forall x, L' x = L x \/ reachable (has_edge G) w x) ] \*
         match res with
         | ForwardCyclic =>
           \[ exists t, M t = visited_backward /\ reachable (has_edge G) w t ]
         | ForwardCompleted =>
           \$ ϕ G L' \*
           \[ (forall t1 t2,
                 L t1 < new_w_level ->
                 reachable (has_edge G) w t1 ->
                 has_edge G t1 t2 ->
                 M t2 <> visited_backward)
              /\ InvExcept
                   (set_st (fun x => reachable (has_edge G) w x /\ L' x = new_w_level))
                   G L' I' ]
         end)).
Proof.
  xspecO_refine straight_line.
  intros. xcf. intro HInv.
  xpay. xapp~. xapp~.
  xapply (>> spec visit_forward_specO g G L (fupdate L w new_w_level)
             __ (deltap G L w (L w + 1) new_w_level)).
  { applys~ invf_init. }
  { unfold pot_inv. split; [| apply~ deltap_nonneg].
    rewrite potential_bump_levels_sub // edges_unvisited_fupdate_sub //. pols.
    rewrite -Inv_potential_nonneg // Z.add_0_l. apply card_le_of_incl'.
    now apply finite_graph_edges. now apply edges_unvisited_edges. }
  { rewrite /ϕ credits_split_eq. hsimpl.
    piggybank+ (cost visit_forward_specO _). piggybank: *.
    rewrite -/potential_cst stack_potential_cons stack_potential_nil. pols.
    rewrite potential_bump_levels_sub //. pols. piggybank: * done. }

  intros res. hpull as L' I'. intros (HL & HLw & HLM & Hres). piggybank: *0.
  destruct res.
  { hsimpl; try splits~.
    { destruct Hres as (t&Ht1&Ht2). exists t. splits~.
      applys~ covariant_rtclosure. rel_crush. } }
  { destruct Hres as (?&?&?&?&HR). hsimpl~.
    { rewrite /ϕ -/potential_cst credits_split_eq. hsimpl~. }
    splits~;[|].
    { intros. eapply HR, rtclosure_r. apply~ reachable_edge_to_upd_below.
      now apply HInv. unfolds~. }
    (* Prove [InvExcept] on the updated graph. *)
    constructors~.
    { applys~ Inv_acyclic. }
    { (* levels can only increase so they are still bigger than 1 *)
      intro x. specializes HL x. forwards~: Inv_levels x. branches~. }
    { intros x Hx. rewrites~ <-(>>Inv_levels_outside_graph HInv x). } }

  cleanup_cost. monotonic. dominated.
Qed.

End Forward_traversal.

Hint Unfold edge_to_upd : rel_crush.
Hint Extern 1 (edge_to_upd _ _ _ _ _) => now (unfold edge_to_upd; splits~).

Hint Extern 1 (RegisterSpec forward_traversal) =>
  Provide (provide_specO forward_traversal_spec).
