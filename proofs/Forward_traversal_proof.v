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
Require Import Label.Plugin.

Require Import TLCBuffer LibRelationExtra CFIteration LibTacticsExtra.
Require Import Entry GraphModel GraphImpl GraphInv Graph Paths.
Require Import IFold_proof.

Open Scope set_scope.
Open Scope graph_scope.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

Ltac auto_tilde ::= eauto with graph maths.

(******************************************************************************)

Definition edge_to_upd G L0 new_level :=
  fun x y => has_edge G x y /\ L0 x < new_level.

Hint Unfold edge_to_upd : rel_crush.
Hint Extern 1 (edge_to_upd _ _ _ _ _) => now unfolds~ edge_to_upd.

Definition incoming_partial G L (visited_edge: set (node * node)) I y :=
     I y \c incoming_level G L y
  /\ (forall x, incoming_level G L y x -> ~ x \in I y -> ~ (x, y) \in visited_edge).

(* par contraposée *)
(* (incoming_level G L y \n dom visited_edge) \c I y \c incoming_level G L y *)

Record invf
       G L0 L M I0 I (new_level: int) (source: node) (target: set node)
       (visited: set node) (visited_edge: set (node * node))
       (stack: list node) (processing: list (node * node)) :=
{
  invf_source: source \in visited;
  invf_target: target \# visited;

  invf_visited_level: forall x,
    x \in visited -> new_level <= L x;
  invf_notvisited_level: forall x,
    ~ x \in visited -> L x = L0 x;

  invf_stack: Forall (fun x =>
       x \in nodes G
    /\ x \in visited
    /\ L x = new_level
    /\ L0 x < new_level
  ) stack;

  (* currently useless *)
  invf_stack_nodup: noduplicates stack;

  invf_processing: Forall (fun '(x, y) =>
         x \in visited
      /\ edge_to_upd G L0 new_level x y
    ) processing;

  invf_visited_reachable: forall x,
    x \in visited -> reachable (edge_to_upd G L0 new_level) source x;

  invf_visited_edge: forall x y,
    x \in visited -> edge_to_upd G L0 new_level x y ->
    (x, y) \in visited_edge \/ mem x stack \/ mem (x, y) processing;

  invf_visited_edge_edge: forall x y,
    (x, y) \in visited_edge -> edge_to_upd G L0 new_level x y;

  invf_visited_edge_visited: forall x y,
    (x, y) \in visited_edge -> x \in visited /\ y \in visited;

  invf_levels_pseudotopo:
    levels_pseudotopo G L0;

  invf_level_increases: forall x,
    L x = L0 x
    \/ (L0 x < L x /\ L x = new_level);

  invf_incoming0:
    I0 = incoming_level G L0;

  invf_incoming_notvisited: forall y,
    ~ y \in visited ->
    I y = I0 y;

  invf_incoming_visited: forall y,
    y \in visited ->
    incoming_partial G L visited_edge I y;
    (* couper incoming_partial en deux invariants *)

  invf_incoming_monotonic_above_level: forall y,
    new_level <= L0 y ->
    I0 y \c I y;

  (* invf_edges_at_level: *)
  (*   at_least_k_edges_at_level G L; *)
}.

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
  splits; intro; rew_set in *; unpack.
  - rewrite fupdate_eq in *. case_if~. false. math.
  - fupdate_case.
Qed.

(******************************************************************************)

Hint Resolve noduplicates_cons_tail noduplicates_cons_nomem.

Lemma invf_in_stack_node :
  forall G L0 L M I0 I new_level source target visited visited_edge x stack P,
  invf G L0 L M I0 I new_level source target visited visited_edge stack P ->
  mem x stack -> x \in nodes G.
Proof.
  introv HI HM. forwards~: Forall_mem_inv HI HM. tauto.
Qed.

Hint Resolve invf_in_stack_node.

(* Lemma invf_processing_notvisited : *)
(*   forall G L0 L M I0 I new_level source target visited visited_edge x y stack P, *)
(*   invf G L0 L M I0 I new_level source target visited visited_edge stack ((x, y) :: P) -> *)
(*   (x, y) \notin visited_edge. *)
(* Proof. *)
(*   introv HI. *)
(*   forwards~ [[? ?] ?]: Forall_cons_inv (invf_processing HI). *)
(*   forwards~ HX: invf_visited_edge HI x y. rew_listx in HX. *)
(*   branchx; [now false|now false| auto]. *)
(* Qed. *)

Ltac invp :=
  match goal with H: (_,_) = (_,_) |- _ => inversion H end.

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
      forwards~: invf_visited_edge_visited HI x y. tauto. } }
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
  constructor; try solve[apply HI].
  { rew_set. left. applys~ HI. }
  { applys~ disj_union_singl. applys HI. }
  { intros z Hz. rew_set in Hz. branches; [ now applys~ HI | subst z ].
    math. }
  { intros z Hz. rew_set in Hz. rew_logic in Hz. unpack.
    applys~ HI. }
  { applys Forall_pred_incl. now applys~ invf_stack.
    intros z (?&?&?). rew_set. tauto. }
  { forwards [? HF]: Forall_cons_inv (invf_processing HI).
    applys~ Forall_pred_incl HF. intros [x' y'] [? ?]. splits~.
    rew_set. tauto. }
  { intros z Hz. rew_set in Hz. branches; [ now applys~ HI | subst z ].
    applys~ (>> rtclosure_r x). now applys~ HI. }
  { intros x' y' Hx' Hx'y'. rew_set in *. branches.
    { forwards~: invf_visited_edge HI x' y'. rew_listx in *. tauto. }
    { subst x'.
      tests: (y \in visited).
      { forwards~: invf_visited_edge HI y y'. rew_listx in *. tauto. }
      { forwards~: invf_notvisited_level. unfolds edge_to_upd. math. } } }
  { intros x' y' Hx'y'. rew_set in Hx'y'. branches.
    { applys~ invf_visited_edge_edge. }
    { invp; subst. unfolds~. } }
  { intros x' y' Hx'y'. rew_set in *. branches.
    { forwards~ [? ?]: invf_visited_edge_visited HI x' y'. }
    { invp. tauto. } }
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
  { rew_set. left. apply HI. }
  { applys~ disj_union_singl. applys HI. }
  { intros z Hz. rew_set in Hz. fupdate_case.
    branches; [now applys~ HI | subst z]. false~. }
  { intros z Hz. rew_set in Hz. rew_logic in Hz. unpack.
    fupdate_case. applys~ HI. }
  { rew_listx. rew_set. repeat splits~.
    { fupdate_case. }
    { forwards~ [?|?]: invf_level_increases HI y. }
    { eapply Forall_pred_incl. now applys~ HI. intros ? ?. unpack.
      rew_set. fupdate_case. } }
  { applys~ noduplicates_cons; [| now applys~ HI]. intro My.
    forwards~: Forall_mem_inv HI My. math. }
  { forwards [[? ?] HF]: Forall_cons_inv (invf_processing HI).
    applys~ Forall_pred_incl HF. intros [x' y'] [? ?]. rew_set. splits~. }
  { intros z Hz. rew_set in Hz. branches; [now applys~ HI | subst z].
    applys~ (>> rtclosure_r x). now applys~ HI. }
  { intros x' y' Hx' Hx'y'. rew_set in *. rew_listx in *. branches~;[].
    forwards~: invf_visited_edge HI x' y'. rew_listx in *. tauto. }
  { intros x' y' Hx'y'. rew_set in Hx'y'. branches.
    { applys~ invf_visited_edge_edge. }
    { invp; subst. unfolds~. } }
  { intros x' y' Hx'y'. rew_set in *. branches.
    now forwards~ [? ?]: invf_visited_edge_visited HI x' y'. invp; tauto. }
  { intros z. fupdate_case.
    { subst z. forwards~ [<-|?]: invf_level_increases HI y. }
    { applys~ HI. } }
  { intro y'. rew_set. rew_logic. intros (Hy'&?). intro z.
    fupdate_case. forwards~ ->: invf_incoming_notvisited HI y'. tauto. }
  { intro y'. rew_set. intro Hy'.
    destruct (or_inv_classic_r Hy') as [->|(?&?)]; clear Hy'.
    { applys~ incoming_partial_init_edge.
      { forwards~ [?|?]: invf_level_increases HI x.
        forwards~: invf_visited_level HI x. (* lemma *) }
      { intros z Hz. forwards~ (?&?): invf_visited_edge_visited.
        forwards~: invf_visited_level HI y. math. } }
    { forwards~: invf_incoming_visited HI y'.
      applys~ incoming_partial_unrelated_I incoming_partial_unrelated_ve.
      applys~ incoming_partial_bump_unrelated_level.
      { applys~ invf_visited_level HI y'. }
      { intro Hyy'. forwards~ (?&?): invf_visited_edge_visited Hyy'.
        forwards~: invf_visited_level HI y. math. } } } (* blerg *)
  { intros y' Hy'. forwards~: invf_incoming_monotonic_above_level.
    eapply incl_trans;[typeclass|apply H|].
    rew_set. intro z. fupdate_case. subst y'.
    false. forwards~ [?|?]: invf_level_increases HI y; math. }
  (* { intros k Hk z Hz. *)
  (*   assert (z <> y). { *)
  (*     intro; subst z. *)
  (*     destruct Hz as (Hz1 & Hz2 & Hz3). fupdate_case_in Hz2. *)
  (*     assert (reachable (has_edge G) source y). *)
  (*     { assert ((x,y) \in visited_edge). *)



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
  constructor; try solve[apply HI].
  { rew_set. left. apply HI. }
  { apply~ disj_union_singl. apply HI. }
  { intros z Hz. rew_set in Hz. branches; [now applys~ HI | subst z].
    math. }
  { intros z Hz. rew_set in Hz. rew_logic in Hz. unpack. applys~ HI. }
  { eapply Forall_pred_incl. applys~ HI. intros z (?&?&?).
    rew_set. tauto. }
  { forwards~ [[? ?] HF]: Forall_cons_inv (invf_processing HI).
    applys~ Forall_pred_incl. intros [? ?] [? ?]. rew_set. splits~. }
  { intros z Hz. rew_set in Hz. branches; [now applys~ HI | subst z].
    applys~ (>> rtclosure_r x). applys~ HI. }
  { intros x' y' Hx' Hx'y'. rew_set in *. branches.
    { forwards~: invf_visited_edge HI x' y'. rew_listx in *. tauto. }
    { subst x'. unfolds edge_to_upd.
      forwards~ [?|?]: invf_level_increases HI y; math. } }
  { intros x' y' Hx'y'. rew_set in Hx'y'. branches.
    applys~ HI. invp; subst. unfolds~. }
  { intros x' y' Hx'y'. rew_set in *. branches.
    now forwards~ [? ?]: invf_visited_edge_visited HI x' y'. invp; tauto. }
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
  constructor; try solve[apply HI].
  { forwards~: invf_stack HI. rew_listx in *. tauto. }
  { forwards~: invf_stack_nodup HI. }
  { apply Forall_map. rewrite~ Forall_eq_forall_mem.
    intros y Hy. splits. (* bleh *)
    { forwards~ [? ?]: Forall_cons_inv (invf_stack HI). tauto. }
    { unfolds~. splits~. forwards~ [? ?]: Forall_cons_inv (invf_stack HI). } }
  { intros x' y' Hx' Hx'y'.
    forwards~: invf_visited_edge HI x' y'. rew_listx in *.
    repeat branches~; try (now false);[].
    subst x'. do 2 right. unfold mkedges. apply mem_map.
    forwards~: mem_of_has_edge Hys. unfolds in Hx'y'. tauto. }
Qed.

Lemma double_inclusion : forall A (s1 s2 : set A),
  s1 \c s2 ->
  s2 \c s1 ->
  s1 = s2.
Proof. introv H1 H2. rew_set in *. firstorder. Qed.

Lemma invf_complete : forall G L0 L M I0 I new_level source target visited visited_edge,
  invf G L0 L M I0 I new_level source target visited visited_edge nil nil ->
  levels_pseudotopo G L /\
  I = incoming_level G L /\
  (forall t, reachable (edge_to_upd G L0 new_level) source t ->
             t \in visited).
Proof.
  introv HI. splits.
  { unfold levels_pseudotopo. intros x y Hxy.
    forwards~ HL0: invf_levels_pseudotopo HI x y.
    forwards~ [->|(Ix1&Ix2)]: invf_level_increases HI x.
    { forwards~ [?|?]: invf_level_increases HI y. }
    { rewrite Ix2 in *.
      forwards~ [Ey|(Iy1&Iy2)]: invf_level_increases HI y;[].
      rewrite <-Ey in *.
      tests: (x \in visited).
      { forwards~: invf_visited_edge HI x y.
        rew_listx in *. branches~; try (now false).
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
        { forwards~: invf_visited_edge HI x y. rew_listx in *. tauto. }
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
        unfold incoming_level in *. destruct Hx as (?&Hx). splits~.
        rewrites~ (>> invf_notvisited_level HI y). rewrite <-Hx.

        forwards~ [?|(?&?)]: invf_level_increases HI x;[]. false.
        assert (~ x \in visited).
        { intro. forwards~ HH: invf_visited_edge HI x y. rew_listx in HH.
          branches~. forwards~: invf_visited_edge_visited. tauto. }
        forwards~: invf_notvisited_level HI x. math. }
      { rewrite incoming_level_as_set in Hx |- *. rew_set in *.
        unfold incoming_level in *. destruct Hx as (?&Hx). splits~.
        rewrites~ (>> invf_notvisited_level HI y) in Hx. rewrite <-Hx.

        (* copy/paste from previous case *)
        forwards~ [?|(?&?)]: invf_level_increases HI x;[]. false.
        assert (~ x \in visited).
        { intro. forwards~ HH: invf_visited_edge HI x y. rew_listx in HH.
          branches~. forwards~: invf_visited_edge_visited. tauto. }
        forwards~: invf_notvisited_level HI x. math. } } }

  { lets: ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
    - applys~ invf_source.
    - intros y z ? ? ?.
      lets Hedge: invf_visited_edge HI y z. rew_listx in Hedge.
      applys~ (>> invf_visited_edge_visited HI y z). tauto. }
Qed.

(******************************************************************************)

Definition marked M m : set node :=
  \set{ x | M x = m }.

Lemma invf_complete' : forall G L0 L M I0 I new_level source m visited visited_edge,
  invf G L0 L M I0 I new_level source (marked M m) visited visited_edge nil nil ->
  levels_pseudotopo G L /\
  I = incoming_level G L /\
  at_least_k_edges_at_level G L /\
  (forall t, reachable (edge_to_upd G L0 new_level) source t ->
             M t <> m).
Proof.
  introv HI.
  forwards (?&?&HR): invf_complete HI. splits~.
  { admit. }
  { intros t Rt. specializes HR t Rt.
    forwards~ HT: invf_target HI. rew_set in HT. specializes HT t. tauto. }
Qed.

Definition visit_forward_spec :
  forall g G L0 L M I0 I E,
  forall (new_level: int) (source: node)
         (m: mark) (stack: list node) (visited: set node) (visited_edge: set (node * node)),
  acyclic G ->
  invf G L0 L M I0 I new_level source (marked M m) visited visited_edge stack nil ->
  app visit_forward [g new_level m stack]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (res: forward_traversal_result_) =>
      Hexists L' I', g ~> GraphImpl G L' M I' E \*
      \[
        (forall x, L' x = L0 x \/ (L0 x < L' x /\ L' x = new_level)) /\
        (new_level <= L' source) /\
        (forall x, M x = m -> L' x = L0 x) /\
        match res with
         | F_FoundPath =>
           exists t, M t = m /\
                     reachable (edge_to_upd G L0 new_level) source t
         | F_Done =>
           levels_pseudotopo G L' /\
           I' = incoming_level G L' /\
           at_least_k_edges_at_level G L' /\
           (forall t, reachable (edge_to_upd G L0 new_level) source t ->
                      M t <> m)
         end ]).
Proof.
  introv. sets_eq measure: (card (nodes_below G L new_level) + length stack).
  gen L M I visited visited_edge stack. induction_wf IH: (downto 0) measure; hide IH.
  introv ->. xcf.
  xmatch_no_intros.
  { (* the stack is empty, we are done. *)
    intros ->. xrets~.
    split. now applys~ invf_level_increases.
    split. { applys~ invf_visited_level. applys~ invf_source. }
    split. { intros x Hx. applys~ invf_notvisited_level.
             forwards~ HT: invf_target. rew_set in HT. specializes~ HT x. }
    applys~ invf_complete'. }

  Transparent node. fold node in *. (* ?? *) Global Opaque node.
  xcleanpat. intros x stack' ->.
  xapp~ as ys. intros [ys_nodup Hys].

  xfun as foldf. hide Sfoldf. xlet as [stack'' continue].

  (* TODO: lemma? *)
  assert (L0 x < new_level).
  { forwards~: invf_stack __. rew_listx~ in *. }

  (* Loop invariant for fold *)
  xapp_spec~ ifold_remaining_spec
    (fun (ys': list node) (stack'': list node) (continue: bool) =>
      Hexists L' I' visited visited_edge ys'', g ~> GraphImpl G L' M I' E \*
      \[ invf G L0 L' M I0 I' new_level source (marked M m) visited visited_edge stack'' (mkedges x ys'')
         /\ (if continue then ys'' = ys' else True)
         /\ x \in visited
         /\ (if continue then True else
               exists t, M t = m /\
               reachable (edge_to_upd G L0 new_level) source t)
         /\ (card (nodes_below G L' new_level) + length stack'' <=
             card (nodes_below G L new_level) + length stack')
    ]).

  (* body of the loop *)
  { intros y ys' stack'' Hys'. xpull.
    intros L' I' visited' visited_edge' ys'' (Hinv&->&Hxv&Hstop&Hcard).
    unfold ccai_normal. xapp.
    xapps~. xapps~. xif.
    { (* we found a cycle; stop the traversal *)
      xbreak~. splits~;[].
      exists y. splits~. apply rtclosure_r with x. now applys~ Hinv.
      unfolds~. }

    assert (~ y \in (marked M m)). { unfold marked. rew_set. autos. }
    xapps~. xif.
    { (* L' y < new_level *)
      xapps~. xapps~. xcontinue~. split. now apply~ invf_bump_lower_level.
      rew_set. rew_listx. splits~;[].
      rewrite~ nodes_below_fupdate. rewrite~ card_diff_single'.
      { apply finite_nodes_below. }
      { unfold nodes_below. rew_set. splits~. } }
    xrets~. xif.
    { (* L' y = new_level *)
      xapps~. xcontinue~. split. now apply~ invf_already_at_level.
      rew_set. tauto. }
    { (* L' y > new_level *)
      asserts~: (L' y > new_level).
      xcontinue~. split. now apply~ invf_skip_higher_level.
      rew_set. tauto. } }

  (* entering the loop *)
  { split. now applys~ invf_stack_pop.
    splits~. forwards~: invf_stack __. rew_listx in *. tauto. }

  (* the rest of the program. *)
  xpull. intros ys' L' I' visited' visited_edge' ys'' (Hinv'&?&?&?&?) Hcontinue.
  xmatch;[]. xif.
  { (* F_FoundPath *)
    case_if~;[]. xrets~. splits~.
    now apply~ invf_level_increases.
    { apply~ invf_visited_level. apply~ invf_source. }
    { intros x' Hx'. applys~ invf_notvisited_level.
      forwards~ HT: invf_target. rew_set in HT. specializes~ HT x'. (* lemma *)} }

  case_if~;[]. subst ys'' ys'.
  (* Tail-recursive call. *)
  xapp~ Hinv'. now rew_list~.
Qed.


(******************************************************************************)

Lemma invf_init : forall G L M I E w new_w_level m,
  w \in nodes G ->
  M w <> m ->
  L w < new_w_level ->
  Inv G L I E ->
  invf G L (fupdate L w new_w_level) M I (fupdate I w \{})
       new_w_level w (marked M m) \{w} \{} (w :: nil) nil.
Proof.
  introv Nw Tw Hw HI.
  constructor.
  { rew_set. tauto. }
  { rew_set. intros. rew_set in *. substs~. }
  { intros. rew_set in *. subst x. fupdate_case. }
  { intros. fupdate_case. }
  { rew_listx. rew_set. repeat splits~. fupdate_case. }
  { apply noduplicates_one. }
  { rew_listx~. }
  { intros. rew_set in *. subst x. apply rtclosure_refl. }
  { intros. rew_set in *. subst x. rew_listx. tauto. }
  { intros. rew_set in *. false. }
  { intros ? ?. rew_set. tauto. }
  { apply HI. }
  { intros. fupdate_case. substs~. }
  { apply HI. }
  { intro y. rew_set. intros. fupdate_case. tauto. }
  { intro y. rew_set. intros ->. split.
    { fupdate_case. apply empty_incl. }
    { intros. intro HH. rew_set in HH. tauto. } }
  { intros. fupdate_case. subst y. math. apply incl_refl. }
Qed.

Definition forward_traversal_spec :
  forall g G L M E (w: node) (new_w_level: int) (visited_backward: mark),
  w \in nodes G ->
  L w < new_w_level ->
  M w <> visited_backward ->
  app forward_traversal [g w new_w_level visited_backward]
    PRE (g ~> Graph G L M E)
    POST (fun (res: forward_traversal_result_) =>
      Hexists L',
      \[    L' w = new_w_level
         /\ (forall x, M x = visited_backward -> L' x = L x) ] \*
      match res with
      | F_FoundPath =>
        Hexists I', g ~> GraphImpl G L' M I' E \*
        \[ exists t, M t = visited_backward /\ reachable (has_edge G) w t ]
      | F_Done =>
        \[ forall t, reachable (edge_to_upd G L new_w_level) w t ->
                     M t <> visited_backward ] \*
        g ~> Graph G L' M E
      end).
Proof.
  intros. xcf. xopen g. xpull; intros I HInv.
  xapp~. xapp~.
  xapp_spec visit_forward_spec (>> L w (\{w}:set node)).
  { applys~ Inv_acyclic. }
  { applys~ invf_init. }

  intros res. hpull as L' I'. intros (HL & HLw & HLM & Hres). destruct res.
  { hsimpl; try splits~.
    { destruct Hres as (t&Ht1&Ht2). exists t. splits~.
      applys~ covariant_rtclosure. rel_crush. }
    { forwards~ [?|?]: HL w. } }
  { destruct Hres as (?&?&?&?). xclose~ g.
    { (* Prove [Inv] on the updated graph. *)
      constructors~.
      { applys~ Inv_acyclic. }
      { (* levels can only increase so they are still bigger than 1 *)
        intro x. specializes HL x. forwards~: Inv_levels x. branches~. }
      { applys~ Inv_entries_domain. }
      { applys~ Inv_entries_inj. } }
    { hsimpl~. splits~;[]. forwards~ [?|?]: HL w. } }
Qed.

Hint Extern 1 (RegisterSpec forward_traversal) =>
  Provide forward_traversal_spec.
