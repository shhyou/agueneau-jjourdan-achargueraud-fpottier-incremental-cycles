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

  invf_visited_reachable: forall x,
    x \in visited -> reachable (edge_to_upd G L0 new_level) source x;

  (* invf_visited_step: forall x y, *)
  (*   x \in visited -> edge_to_upd G L0 new_level x y -> *)
  (*   y \in visited \/ mem x stack \/ mem y processing; *)

  invf_visited_edge: forall x y,
    x \in visited -> edge_to_upd G L0 new_level x y ->
    (x, y) \in visited_edge \/ mem x stack \/ mem (x, y) processing;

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

  invf_incoming_monotonic_above_level: forall y,
    new_level <= L0 y ->
    I0 y \c I y;
}.

(******************************************************************************)

Definition fupdate_add A B (f: A -> set B) a b :=
  fupdate f a (f a \u \{b}).

Definition nodes_below G L (l: int): set node :=
  \set{ x \in nodes G | L x < l }.

Lemma finite_nodes_below : forall G L l, finite (nodes_below G L l).
Proof.
  eauto using finite_incl, comprehension_incl, finite_graph.
Qed.

Lemma nodes_below_fupdate : forall G L x l,
  L x < l ->
  nodes_below G (fupdate L x l) l = nodes_below G L l \- \{x}.
Proof.
  intros. unfold nodes_below. rew_set. intro z.
  splits; intro; rew_set in *; unpack.
  - rewrite fupdate_eq in *. case_if~. false. math.
  - fupdate_case.
Qed.

(* Lemma nodes_below_updateL : forall G L nodes l, *)
(*   nodes_below G (updateL nodes l L) l = *)
(*   (nodes_below G L l) \- \set{ x | mem x nodes /\ L x < l }. *)
(* Proof. *)
(*   intros. unfold nodes_below. rew_set. intro x. rew_set. *)
(*   split; intros H; unpack. *)
(*   - rewrite updateL_eq in *. case_if~; unpack. false. math. *)
(*   - rew_logic in *. splits~. rewrite updateL_eq. case_if~. tauto. *)
(* Qed. *)

(*
Lemma termination_lemma : forall G L new_level stack y ys,
  noduplicates ys ->
  Forall (fun y => y \in nodes G) ys ->
  ~ mem y ys ->
  y \in nodes G ->
  L y < new_level ->
  card (nodes_below G (fupdate (updateL ys new_level L) y new_level) new_level) +
   (1 + length (updateStack ys new_level L stack)) <=
  card (nodes_below G L new_level) + length stack.
 Proof.
  intros.
  rewrite nodes_below_fupdate by rewrites~ updateL_same.
  rewrite nodes_below_updateL.
  rewrite card_diff_single'; cycle 1.
  { now auto using finite_remove, finite_nodes_below. }
  { rew_set. rew_logic'. unfold nodes_below. rew_set. splits~. }
  ring_simplify. rewrite card_diff_incl'; cycle 1.
  { now auto using finite_nodes_below. }
  { applys finite_of_list_covers ys. intros ?. rew_set. tauto. }
  { rew_set. intros x'. rew_set. unfold nodes_below. rew_set.
    intros; unpack. splits~. forwards~: Forall_mem_inv. }
  unfold updateStack. rew_list.
  enough (length (filter (fun x => L x < new_level) ys)
          <= card \set{x | mem x ys /\ L x < new_level})
    by math.
  erewrite list_repr_inv_card. unfold length. reflexivity.
  split. now apply~ noduplicates_filter.
  introx x'. rew_listx. rew_set. tauto.
Qed.
*)

(******************************************************************************)

(*

Definition L_loop_inv G L stack :=
  forall x y,
    has_edge G x y ->
    ~ mem x stack ->
    L x <= L y.

Definition I_loop_inv G level L I stack :=
  forall x y,
    has_edge G x y ->
    If L x = level /\ L y < level then
      mem x stack
    else If L x = level /\ L y = level then
      (x \in I y <-> ~ mem x stack)
    else If L x <> level \/ L y > level then
      (x \in I y <-> L x = L y)
    else
      False.

Lemma L_loop_inv_nil : forall G L,
  L_loop_inv G L nil ->
  levels_pseudotopo G L.
Proof.
  intros. unfolds L_loop_inv.
  introx ? ?. applys~ H. rew_listx~.
Qed.

Lemma I_loop_inv_nil : forall G level L I,
  (forall x, forall_ y \in I x, has_edge G y x) ->
  I_loop_inv G level L I nil ->
  I = incoming_level G L.
Proof.
  introv ? HInv. unfolds I_loop_inv. extens. intros x y. iff HI.
  - splits~. change (I x y) with (y \in I x) in HI.
    specializes HInv y x __. rew_listx in HInv.
    repeat case_if~. tauto.
  - destruct HI. specializes HInv y x __. rew_listx in HInv.
    repeat case_if~; tauto.
Qed.

Lemma L_loop_inv_step : forall G level L x ys stack,
  L x = level ->
  to_set ys = out_edges G x ->
  L_loop_inv G L (x :: stack) ->
  L_loop_inv G (updateL ys level L) (updateStack ys level L stack).
Proof.
  introv ? ? HL. unfold L_loop_inv in *.
  intros x' y' ? Hstack'. specializes HL x' y' __.
  rew_listx in HL. rew_logic in HL.
  rewrite updateStack_mem in Hstack'. rew_logic in Hstack'. destruct Hstack' as [? ?].
  rewrites~ (>> updateL_same x').
  tests: (x' = x).
  { rewrite updateL_eq. case_if~. rew_logic in C. branches; [now false~ | math]. }
  specializes~ HL __. rewrite updateL_eq. case_if~.
Qed.

Lemma I_loop_inv_step : forall G level L I x ys stack,
  noduplicates ys ->
  noduplicates stack ->
  L x = level ->
  ~ mem x stack ->
  to_set ys = out_edges G x ->
  L_loop_inv G L (x :: stack) ->
  I_loop_inv G level L I (x :: stack) ->
  I_loop_inv G level
    (updateL ys level L)
    (updateI ys level L x I)
    (updateStack ys level L stack).
Proof.
  introv ? ? ? ? ? HL HI. introx x' y'.
  eapply L_loop_inv_step in HL; eauto. specializes HI x' y' __.
  rew_listx in HI.

  case_if; unpack.
  { (* L' x' = new_level /\ L' y' < new_level -> mem x' stack'' *)
    absurds. intro. forwards~: HL. math. }

  rew_logic in C. case_if; unpack.
  { (* L' x' = new_level /\ L' y' = new_level *)
    clear C.
    repeat case_if in HI; unpack.
    { (* L x' = new_level /\ L y' < new_level *)
      on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite~ updateL_eq in H).
      case_if~; [| false; math]; unpack.
      rewrite~ updateI_upd_lowerlevel. rew_set.

      rewrite updateStack_mem. split; [| tauto]. intros ->. rew_logic.
      splits~. now intuition math. }

    { (* L x' = new_level /\ L y' = new_level *)
      clear C. rew_logic in HI.
      tests: (mem y' ys).
      { rewrite~ updateI_upd_samelevel. rew_set. rewrite updateStack_mem.
        rew_logic'. split.
        { intros [|]. split; [intuition math | tauto].
          split; [intuition math | substs~]. }
        { intros; unpack. rewrite HI. tests~: (x' = x). } }

      { rewrite~ updateI_same. rewrite HI, updateStack_mem. rew_logic.
        splits; intros; unpack; [ intuition math |]. splits~. intros ->.
        asserts~: (mem y' ys). false. }
    }

    { (* L x' <> new_level \/ L y' > new_level *)
      clears C C0.
      branches; swap 1 2.
      { false. on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite~ updateL_same in H). math. }
      assert (L x' < level).
      { on (\< updateL _ _ _ x' = _ \>) (fun H => rewrite updateL_eq in H).
        case_if~. }
      assert (mem x' ys).
      { on (\< updateL _ _ _ x' = _ \>) (fun H => rewrite updateL_eq in H).
        case_if~; unpack; auto. }
      rewrite updateStack_mem. rew_logic'.
      tests: (mem y' ys).
      { rewrite~ updateI_eq. case_if.
        { rew_set. rew_logic. rewrite HI. splits~. tests~: (x' = x). }
        { case_if. { rew_set. tests~: (x' = x). } { rewrite~ HI. } } }
      { rewrite~ updateI_same. rewrite HI.
        on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite~ updateL_same in H). } } }

  rew_logic in C0. case_if.
  { (* L' x' <> new_level \/ L' y' > new_level *)
    clears C C0.
    repeat case_if in HI; unpack.
    { (* L x' = new_level /\ L y' < new_level *)
      rewrite !updateL_eq in *.
      repeat (case_if || branches); unpack; first [ now auto | math ]. }

    { (* L x' = new_level /\ L y' = new_level *)
      rewrite !updateL_eq in *.
      repeat (case_if || branches); unpack; first [ now auto | math ]. }

    { (* L x' <> new_level \/ L y' > new_level *)
      clears C C0.

      tests: (mem y' ys).
      { rewrite~ updateI_eq.
        case_if; rew_set;
        try case_if; rewrite ?HI, !updateL_eq in *;
        split; intros; repeat (case_if || branches); unpack;
          try first [ now auto | false~ | math ].
      }
      { rewrite~ updateI_same. rewrite HI.
        rewrite updateL_same with (x := y'); auto.
        rewrite !updateL_eq in *.
        branches; branches; split; intros; repeat case_if~; case_if~. } } }

    { rew_logic in C1. (* ?? *) unpack.
      repeat ((branches; try now false); []). math. }
Qed.
*)
Hint Resolve noduplicates_cons_tail noduplicates_cons_nomem.

Lemma invf_in_stack_node :
  forall G L0 L M I0 I new_level source target visited visited_edge x stack P,
  invf G L0 L M I0 I new_level source target visited visited_edge stack P ->
  mem x stack -> x \in nodes G.
Proof.
  introv HI HM. forwards~: Forall_mem_inv HI HM. tauto.
Qed.

Hint Resolve invf_in_stack_node.

Lemma invf_processing_weaken : forall G L0 L M I I0 new_level source target visited visited_edge stack P P',
  suffix P' P ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack P' ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack P.
Proof.
  introv HS HI.
  constructor; try solve[apply HI].
  { intros x y Hx Hxy. forwards~: invf_visited_edge HI x.
    branches~;[]. forwards~: suffix_mem. }
Qed.

Ltac invp :=
  match goal with H: (_,_) = (_,_) |- _ => inversion H end.

Lemma incoming_level_as_set : forall G L y,
  incoming_level G L y = \set{ x | incoming_level G L y x }.
Proof. intros. reflexivity. Qed.

Lemma invf_notvisited_incoming_above_level : forall G L0 L M I0 I new_level source target visited visited_edge stack processing y,
  ~ y \in visited ->
  new_level <= L y ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack processing ->
  incoming_partial G L visited_edge I y.
Proof.
  introv Hy HLy HI. split.
  { (* FIXME: this proof is very ugly *)
    rewrites~ (>>invf_incoming_notvisited HI y). rewrites~ (>>invf_incoming0 HI).
    rewrite incoming_level_as_set. rew_set. intros x Hx. rew_set in Hx.
    rewrite incoming_level_as_set. rew_set. unfold incoming_level in Hx |- *.
    destruct Hx as [? Hx]. splits~.
    rewrites~ (>> invf_notvisited_level HI y). rewrite <-Hx.
    forwards~ [?|?]: invf_level_increases HI x.
    forwards~: invf_notvisited_level. }
  { intros x Hx1 Hx2 Hedge.
    forwards~: invf_visited_edge_visited HI x y. tauto. }
Qed.

Lemma invf_incoming_above_level : forall G L0 L M I0 I new_level source target visited visited_edge stack processing y,
  new_level <= L y ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack processing ->
  incoming_partial G L visited_edge I y.
Proof.
  introv Hy HI.
  tests: (y \in visited).
  { applys~ invf_incoming_visited. }
  { applys~ invf_notvisited_incoming_above_level. }
Qed.

Lemma incoming_partial_unrelated : forall G L I visited_edge x y y' I'y',
  y <> y' ->
  incoming_partial G L visited_edge I y ->
  incoming_partial G L (visited_edge \u '{(x, y')}) (fupdate I y' I'y') y.
Proof.
  introv ? (HI1&HI2). split.
  { revert HI1. rewrite incoming_level_as_set. rew_set.
    unfold fupdate_add. fupdate_case. }
  { intros z Hz1 Hz2. fupdate_case_in Hz2. rew_set. rew_logic. splits~.
    congruence. }
Qed.

Lemma incoming_partial_unrelated2 : forall G L I visited_edge x y y',
  y <> y' ->
  incoming_partial G L visited_edge I y ->
  incoming_partial G L (visited_edge \u '{(x, y')}) I y.
Proof.
  introv ? (HI1&HI2). splits~.
  { intros z Hz1 Hz2. rew_set. rew_logic. splits~. congruence. }
Qed.

Lemma incoming_partial_add_edge : forall G L I visited_edge x y y',
  has_edge G x y ->
  L x = L y ->
  incoming_partial G L visited_edge I y ->
  incoming_partial G L (visited_edge \u '{(x, y)}) (fupdate_add I y x) y.
Proof.
  introv ? ? (HI1&HI2). split.
  { revert HI1. rewrite incoming_level_as_set. rew_set.
    unfold fupdate_add. fupdate_case. intros HI1 z. specializes HI1 z.
    rew_set in *. intros [?| ->]. now autos. unfolds~. }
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
  { rewrite incoming_level_as_set. rew_set.
    intro z. fupdate_case. rew_set. intros ->. unfold incoming_level.
    splits~. fupdate_case; fupdate_case; substs~. }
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
  { revert HI1. rewrite incoming_level_as_set. rew_set.
    intros HI1 z. rewrite incoming_level_as_set. rew_set. intros ?.
    specializes HI1 z ___. rew_set in HI1. unfold incoming_level in *. unpack.
    splits~. fupdate_case; fupdate_case; subst z. math. }
  { intros z Hz ? ?.
    destruct Hz as (?&Hz). fupdate_case_in Hz; fupdate_case_in Hz.
    applys~ HI2. unfolds~. }
Qed.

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
  { intros z Hz. rew_set in Hz. branches; [ now applys~ HI | subst z ].
    applys~ (>> rtclosure_r x). now applys~ HI. }
  { intros x' y' Hx' Hx'y'. rew_set in *. branches.
    { forwards~: invf_visited_edge HI x' y'. rew_listx in *. tauto. }
    { subst x'.
      tests: (y \in visited).
      { forwards~: invf_visited_edge HI y y'. rew_listx in *. tauto. }
      { forwards~: invf_notvisited_level. unfolds edge_to_upd. math. } } }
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
      forwards~ [?|?]: invf_level_increases HI x.
      forwards~: invf_visited_level HI x. (* lemma instead of the 2 forwards? *) }
    { forwards~: invf_incoming_visited HI y'.
      applys~ incoming_partial_unrelated. } }
  { intros y' Hy'.
    forwards~: invf_incoming_monotonic_above_level HI y'.
    eapply incl_trans;[|apply H|]. typeclass. (* ?? *)
    rew_set. intro z. unfold fupdate_add. fupdate_case. subst y'.
    rew_set. tauto. }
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
  { intros z Hz. rew_set in Hz. branches; [now applys~ HI | subst z].
    applys~ (>> rtclosure_r x). now applys~ HI. }
  { intros x' y' Hx' Hx'y'. rew_set in *. rew_listx in *. branches~;[].
    forwards~: invf_visited_edge HI x' y'. rew_listx in *. tauto. }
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
      applys~ incoming_partial_unrelated.
      applys~ incoming_partial_bump_unrelated_level.
      { applys~ invf_visited_level HI y'. }
      { intro Hyy'. forwards~ (?&?): invf_visited_edge_visited Hyy'.
        forwards~: invf_visited_level HI y. math. } } } (* blerg *)
  { intros y' Hy'. forwards~: invf_incoming_monotonic_above_level.
    eapply incl_trans;[|apply H|]. typeclass.
    rew_set. intro z. fupdate_case. subst y'.
    false. forwards~ [?|?]: invf_level_increases HI y; math. }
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
  { intros z Hz. rew_set in Hz. branches; [now applys~ HI | subst z].
    applys~ (>> rtclosure_r x). applys~ HI. }
  { intros x' y' Hx' Hx'y'. rew_set in *. branches.
    { forwards~: invf_visited_edge HI x' y'. rew_listx in *. tauto. }
    { subst x'. unfolds edge_to_upd.
      forwards~ [?|?]: invf_level_increases HI y; math. } }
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
    { applys~ incoming_partial_unrelated2. applys~ invf_incoming_visited. } }
Qed.

Definition mkedges x ys :=
  LibList.map (fun y => (x, y)) ys.

Lemma mem_mkedge_of_has_edge : forall G (ys: list node) x y,
  to_set ys = out_edges G x ->
  has_edge G x y ->
  mem (x, y) (mkedges x ys).
Proof.
  introv H E. rewrite <-out_edges_has_edge in E.
Admitted.

Lemma invf_stack_pop :
  forall G L0 L M I0 I new_level source target visited visited_edge stack x ys,
  to_set ys = out_edges G x ->
  invf G L0 L M I0 I new_level source target visited visited_edge (x :: stack) nil ->
  invf G L0 L M I0 I new_level source target visited visited_edge stack (mkedges x ys).
Proof.
  introv Hys HI.
  constructor; try solve[apply HI].
  { forwards~: invf_stack HI. rew_listx in *. tauto. }
  { forwards~: invf_stack_nodup HI. }
  { intros x' y' Hx' Hx'y'.
    forwards~: invf_visited_edge HI x' y'. rew_listx in *.
    repeat branches~; try (now false);[].
    subst x'. forwards~: mem_mkedge_of_has_edge Hx'y'. }
Qed.

Lemma double_inclusion : forall A (s1 s2 : set A),
  s1 \c s2 ->
  s2 \c s1 ->
  s1 = s2.
Admitted.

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
      intro x. rew_set. intro Hx. absurds. intros HH. specializes IP2 Hx HH.
      destruct Hx as (?&Hx).

      tests: (x \in visited).
      { tests: (L0 x < new_level).
        { forwards~: invf_visited_edge HI x y. rew_listx in *. branches~. }
        { assert (new_level <= L0 x) by math. clear C1.
          forwards~ [HLx|?]: invf_level_increases HI x; [| false; math].
          forwards~ [?|?]: invf_level_increases HI y; cycle 1.
          { forwards~: invf_levels_pseudotopo HI x y. math. }
          forwards~ Hmon: invf_incoming_monotonic_above_level HI y.
          rew_set in Hmon. specializes Hmon x.
          apply HH. apply Hmon. rewrites~ (>>invf_incoming0 HI).
          rewrite incoming_level_as_set. rew_set. unfolds~. } }
      (* simplify?: (x, y) \in visited_edge -> L0 x < new_level *)

      { forwards~ HL0x: invf_notvisited_level HI x.
        forwards~ HLy: invf_visited_level HI y.
        assert (new_level <= L0 y).
        { forwards~: invf_levels_pseudotopo HI x y. }
        forwards~ Hmon: invf_incoming_monotonic_above_level HI y.
        rew_set in Hmon. specializes Hmon x.
        apply HH. apply Hmon. rewrites~ (>>invf_incoming0 HI).
        rewrite incoming_level_as_set. rew_set. unfolds~. splits~.
        forwards~ [?|?]: invf_level_increases HI x.
        forwards~ [?|?]: invf_level_increases HI y. } }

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

        (* c/c *)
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
  (forall t, reachable (edge_to_upd G L0 new_level) source t ->
             M t <> m).
Proof.
  introv HI.
  forwards (?&?&HR): invf_complete HI. splits~.
  intros t Rt. specializes HR t Rt.
  forwards~ HT: invf_target HI. rew_set in HT. specializes HT t. tauto.
Qed.

Lemma mkedges_suffix : forall x ys ys',
  suffix ys ys' ->
  suffix (mkedges x ys) (mkedges x ys').
Admitted.

Hint Resolve mkedges_suffix.

Definition visit_forward_spec :
  forall g G L0 L M I0 I E,
  forall (new_level: int) (source: node)
         (m: mark) (stack: list node) (visited: set node) (visited_edge: set (node * node)),
  acyclic G ->
  (* noduplicates stack -> *)
  (* Forall (fun x => x \in nodes G) stack -> *)
  (* Forall (fun x => L x = new_level) stack -> *)
  (* (forall x y, y \in I x -> has_edge G y x) -> *)
  (* L_loop_inv G L stack -> *)
  (* I_loop_inv G new_level L I stack -> *)

  invf G L0 L M I0 I new_level source (marked M m) visited visited_edge stack nil ->

  app visit_forward [g new_level m stack]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (res: forward_traversal_result_) =>
      Hexists L' I', g ~> GraphImpl G L' M I' E \*
      \[
        (forall x, L' x = L0 x \/ (L0 x < L' x /\ L' x = new_level)) /\
        match res with
         | F_FoundPath =>
           exists t, M t = m /\
                     reachable (edge_to_upd G L0 new_level) source t
         | F_Done =>
           levels_pseudotopo G L' /\
           I' = incoming_level G L' /\
           (forall t, reachable (edge_to_upd G L0 new_level) source t ->
                      M t <> m)
         end ]).
Proof.
  introv. sets_eq measure: (card (nodes_below G L new_level) + length stack).
  gen L M I visited visited_edge stack. induction_wf IH: (downto 0) measure; hide IH.
  introv ->. xcf.
  xmatch_no_intros.
  { (* the stack is empty, we are done. *)
    intros ->. xrets~. split. now applys~ invf_level_increases.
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
      Hexists L' I' visited visited_edge, g ~> GraphImpl G L' M I' E \*
      \[ invf G L0 L' M I0 I' new_level source (marked M m) visited visited_edge stack''
           (mkedges x (if continue then ys' else ys))
         /\ x \in visited
         /\ (if continue then True else
               exists t, M t = m /\
               reachable (edge_to_upd G L0 new_level) source t)
    ]).

  (* xapp ys (fun (visited: list node) (acc: list node) => *)
  (*   let L' := updateL visited new_level L in *)
  (*   let I' := updateI visited new_level L x I in *)
  (*   g ~> GraphImpl G L' M I' E \* *)
  (*   \[ acc = updateStack visited new_level L stack' /\ *)
  (*      Forall (fun x => x \in nodes G) acc /\ *)
  (*      Forall (fun x => L' x = new_level) acc /\ *)
  (*      (forall x' y', y' \in I' x' -> has_edge G y' x') /\ *)
  (*      (card (nodes_below G L' new_level) + length acc <= *)
  (*       card (nodes_below G L new_level) + length stack') *)
  (*   ] *)
  (* ). exact nil. *)

  (* body of the loop *)
  { intros y ys' stack'' Hys'. xpull. intros L' I' visited' visited_edge' (Hinv&Hxv&Hstop).
    unfold ccai_normal. xapp.
    xapps~. xapps~. xif.
    { (* we found a cycle; stop the traversal *)
      xbreak~. splits.
      { applys~ invf_processing_weaken. }
      { autos. }
      { exists y. splits~. apply rtclosure_r with x. now applys~ Hinv.
        unfolds~. } }

    assert (~ y \in (marked M m)). { unfold marked. rew_set. autos. }
    xapps~. xif.
    { (* L' y < new_level *)
      xapps~. xapps~. xcontinue~. split.
      { apply invf_bump_lower_level; [..|now apply Hinv]; autos. }
      { rew_set. tauto. } }
    xrets~. xif.
    { (* L' y = new_level *)
      xapps~. xcontinue~. split.
      { apply invf_already_at_level; [..|now apply Hinv]; autos. }
      { rew_set. tauto. } }
    { (* L' y > new_level *)
      asserts~: (L' y > new_level).
      xcontinue~. split.
      { apply invf_skip_higher_level; [..|now apply Hinv]; autos. }
      { rew_set. tauto. } } }

  (* entering the loop *)
  { split. now applys~ invf_stack_pop.
    forwards~: invf_stack __. rew_listx in *. tauto. }

  (* the rest of the program. *)
  xpull. intros ys' L' I' visited' visited_edge' (Hinv'&?&?) Hcontinue.
  xmatch;[]. xif.
  { (* F_FoundPath *)
    case_if~;[]. xrets~. splits~;[]. applys~ invf_level_increases. }

  case_if~;[]. subst ys'.
  (* Tail-recursive call. *)
  assert (mkedges x nil = nil) as HH by reflexivity. rewrite HH in Hinv'. clear HH.
  xapp~ Hinv'.
  { admit. }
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
  { intros. rew_set in *. subst x. apply rtclosure_refl. }
  { intros. rew_set in *. subst x. rew_listx. tauto. }
  { intros. rew_set in *. false. }
  { apply HI. }
  { intros. fupdate_case. substs~. }
Qed.

Definition forward_traversal_spec :
  forall g G L M E (w: node) (new_w_level: int) (visited_backward: mark),
  w \in nodes G ->
  L w < new_w_level ->
  M w <> visited_backward ->
  app forward_traversal [g w new_w_level visited_backward]
    PRE (g ~> Graph G L M E)
    POST (fun (res: forward_traversal_result_) =>
      match res with
      | F_FoundPath =>
        \[ exists t,
           M t = visited_backward /\ reachable (has_edge G) w t ] \*
        Hexists L' I', g ~> GraphImpl G L' M I' E
      | F_Done =>
        \[ forall t, reachable (edge_to_upd G L new_w_level) w t -> M t <> visited_backward ] \*
        Hexists L', g ~> Graph G L' M E
      end).
Proof.
  intros. xcf. xopen g. xpull; intros I HInv.
  xapp~. xapp~.
  xapp_spec visit_forward_spec (>> L w (\{w}:set node)).
  { applys~ Inv_acyclic. }
  { applys~ invf_init. }

  intros res. hpull as L' I'. intros (HL & Hres). destruct res.
  { hsimpl. destruct Hres as (t&Ht1&Ht2). exists t. splits~.
    applys~ covariant_rtclosure. rel_crush. }
  { destruct Hres as (?&?&?). xclose~ g.
    { (* Prove [Inv] on the updated graph. *)
      constructors.
      { applys~ Inv_acyclic. }
      { (* the pseudotopological ordering has been restored *)
        auto. }
      { (* levels can only increase so they are still bigger than 1 *)
        intro x. specializes HL x. forwards~: Inv_levels x. branches~. }
      { (* incoming edges are valid *)
        auto. }
      { applys~ Inv_entries_domain. }
      { applys~ Inv_entries_inj. } } }
Qed.

Hint Extern 1 (RegisterSpec forward_traversal) =>
  Provide forward_traversal_spec.

(*
Fixpoint fupdate_block A B (f: A -> B) (l: list A) (b: B) :=
  match l with
  | nil => f
  | a :: ls => fupdate_block (fupdate f a b) ls b
  end.

Lemma fupdate_block_cons : forall A B (f: A -> B) (l: list A) (a:A) (b: B),
  fupdate_block f (a :: l) b = fupdate_block (fupdate f a b) l b.
Proof. reflexivity. Qed.

Lemma fupdate_block_eq : forall A B (f: A -> B) (l: list A) (b: B) (a: A),
  fupdate_block f l b a = If mem a l then b else f a.
Proof.
  intros ? ? ? ?. gen f. induction l; intros.
  { rew_listx~. case_if~. }
  { rewrite fupdate_block_cons. rewrite IHl.
    rew_listx. rewrite fupdate_eq. repeat case_if~; tauto. }
Qed.

Lemma fupdate_block_last : forall A B (f: A -> B) (l: list A) (b: B) (a: A),
  fupdate_block f (l & a) b = fupdate (fupdate_block f l b) a b.
Proof.
  intros ? ? ? ?. gen f. induction l; intros.
  { reflexivity. }
  { rewrite fupdate_block_cons. rewrite <-IHl. reflexivity. }
Qed.

Definition updateL (nodes: list node) (new_level: int) L :=
  fupdate_block L (filter (fun x => L x < new_level) nodes) new_level.

Lemma updateL_nil : forall new_level L,
  updateL nil new_level L = L.
Proof. auto. Qed.

Lemma updateL_eq : forall nodes new_level L x,
  updateL nodes new_level L x =
  If mem x nodes /\ L x < new_level then new_level else L x.
Proof.
  intros. unfold updateL.
  case_if; unpack.
  - rewrite fupdate_block_eq. case_if~. rew_listx in C. tauto.
  - rew_logic in C. rewrite fupdate_block_eq. case_if~.
    forwards~: mem_filter_inv. tauto.
Qed.

Lemma updateL_same : forall nodes new_level L x,
  ~ mem x nodes \/ L x >= new_level ->
  updateL nodes new_level L x = L x.
Proof.
  intros. rewrite updateL_eq; case_if~; unpack.
  branches. false. math.
Qed.

Lemma updateL_upd : forall nodes new_level L x,
  mem x nodes ->
  L x <= new_level ->
  updateL nodes new_level L x = new_level.
Proof.
  intros. rewrite updateL_eq; case_if~. rew_logic in *.
  branches. false. math.
Qed.

Lemma updateL_last_eq : forall nodes new_level L x,
  updateL (nodes & x) new_level L =
  If L x < new_level
    then fupdate (updateL nodes new_level L) x new_level
    else updateL nodes new_level L.
Proof.
  intros. unfold updateL. rew_listx. case_if.
  - rewrite~ fupdate_block_last.
  - rew_listx~.
Qed.

Lemma updateL_last_same : forall nodes new_level L x,
  L x >= new_level ->
  updateL (nodes & x) new_level L = updateL nodes new_level L.
Proof.
  intros. rewrite updateL_last_eq. case_if~.
Qed.

Lemma updateL_last_upd : forall nodes new_level L x,
  L x < new_level ->
  updateL (nodes & x) new_level L = fupdate (updateL nodes new_level L) x new_level.
Proof.
  intros. rewrite updateL_last_eq. case_if~.
Qed.

Definition updateStack
  (nodes: list node) (new_level: int) L (stack: list node):
  list node
:=
  rev (filter (fun x => L x < new_level) nodes) ++ stack.

Lemma updateStack_last_eq : forall nodes new_level L stack x,
  updateStack (nodes & x) new_level L stack =
  If L x < new_level
    then x :: updateStack nodes new_level L stack
    else updateStack nodes new_level L stack.
Proof.
  intros. unfold updateStack. rew_listx. case_if; rew_listx~.
Qed.

Lemma updateStack_last_same : forall nodes new_level L stack x,
  L x >= new_level ->
  updateStack (nodes & x) new_level L stack = updateStack nodes new_level L stack.
Proof.
  intros. rewrite updateStack_last_eq. case_if~.
Qed.

Lemma updateStack_last_upd : forall nodes new_level L stack x,
  L x < new_level ->
  updateStack (nodes & x) new_level L stack = x :: updateStack nodes new_level L stack.
Proof.
  intros. rewrite updateStack_last_eq. case_if~.
Qed.

Lemma updateStack_mem : forall nodes new_level L stack x,
  mem x (updateStack nodes new_level L stack) <->
  (mem x nodes /\ L x < new_level) \/ mem x stack.
Proof.
  intros. unfold updateStack. rew_listx~. tauto.
Qed.

Lemma updateStack_noduplicates : forall nodes new_level L stack,
  noduplicates nodes ->
  noduplicates stack ->
  Forall (fun x => L x = new_level) stack ->
  noduplicates (updateStack nodes new_level L stack).
Proof.
  intros. unfold updateStack.
  applys~ noduplicates_app.
  { rewrite noduplicates_rev. applys~ noduplicates_filter. }
  { intro. rew_listx. intros; unpack.
    forwards~: Forall_mem_inv. math. }
Qed.

Definition updateI
  (nodes: list node) (new_level: int) L (x: node) I :
  node -> set node
:=
  LibList.fold_left (fun y I =>
    If L y = new_level then fupdate_add I y x
    else If L y < new_level then fupdate I y \{x}
    else I) I nodes.

Lemma updateI_nil : forall new_level L x I,
  updateI nil new_level L x I = I.
Proof. auto. Qed.

Lemma updateI_cons : forall y nodes new_level L x I ,
  updateI (y :: nodes) new_level L x I =
  updateI nodes new_level L x
    (If L y = new_level then
       fupdate_add I y x
     else If L y < new_level then
       fupdate I y \{x}
     else I).
Proof. auto. Qed.

Lemma updateI_same : forall nodes new_level L x I y,
  ~ mem y nodes \/ L y > new_level ->
  updateI nodes new_level L x I y = I y.
Admitted.

Lemma updateI_last_eq : forall nodes new_level L x y I,
  updateI (nodes & y) new_level L x I =
  If L y = new_level
  then fupdate_add (updateI nodes new_level L x I) y x
  else If L y < new_level then fupdate (updateI nodes new_level L x I) y \{x}
  else updateI nodes new_level L x I.
Proof.
  intros. unfold updateI at 1.
  rewrite fold_left_last. reflexivity.
Qed.

Lemma updateI_last_same : forall nodes new_level L x y I,
  L y > new_level ->
  updateI (nodes & y) new_level L x I = updateI nodes new_level L x I.
Proof.
  intros. rewrite updateI_last_eq. repeat case_if~; false; math.
Qed.

Lemma updateI_last_upd_samelevel : forall nodes new_level L x y I,
  L y = new_level ->
  updateI (nodes & y) new_level L x I =
  fupdate_add (updateI nodes new_level L x I) y x.
Proof.
  intros. rewrite updateI_last_eq. repeat case_if~; false; math.
Qed.

Lemma updateI_last_upd_lowerlevel : forall nodes new_level L x y I,
  L y < new_level ->
  updateI (nodes & y) new_level L x I =
  fupdate (updateI nodes new_level L x I) y \{x}.
Proof.
  intros. rewrite updateI_last_eq. repeat case_if~; false; math.
Qed.

Lemma updateI_eq : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  updateI nodes new_level L x I y =
  If L y = new_level then
    I y \u \{x}
  else If L y < new_level then
    \{x}
  else
    I y.
Admitted.

Lemma updateI_upd_samelevel : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  L y = new_level ->
  updateI nodes new_level L x I y = I y \u \{x}.
Proof.
  intros. rewrite~ updateI_eq. case_if~.
Qed.

Lemma updateI_upd_lowerlevel : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  L y < new_level ->
  updateI nodes new_level L x I y = \{x}.
Proof.
  intros. rewrite~ updateI_eq. case_if~. math. case_if~.
Qed.

Lemma updateI_upd_noupd : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  L y > new_level ->
  updateI nodes new_level L x I y = I y.
Proof.
  intros. rewrite~ updateI_eq. case_if~. math. case_if~.
Qed.
*)

(*   (* body of the loop *) *)
(*   { unfold cca_normal. *)
(*     intros y ys' acc ?. xpull; introx I'; unpack. *)

(*     (* TODO: move into separate lemmas? *) *)
(*     assert (has_edge G x y). *)
(*     { (* TODO: fix asserts~ ? *) *)
(*       assert (mem y ys). *)
(*       { destruct (\< prefix _ ys \>). subst ys. rew_listx~. } *)
(*       auto_tilde. } *)

(*     assert (~ mem y ys'). *)
(*     { forwards~: noduplicates_prefix. forwards~ [? ?]: noduplicates_last_inv. } *)

(*     xapp. xapps~. xrets. *)
(*     rewrite~ updateL_same. xif. *)
(*     { rewrite~ updateL_last_same. *)
(*       rewrite~ updateStack_last_same. *)
(*       rewrite~ updateI_last_upd_samelevel. *)
(*        xapps~. xrets. splits~. *)
(*        intros x' y'. unfold fupdate_add. fupdate_case. subst x'. *)
(*        rew_set. intros; branches; substs~. } *)
(*     xif; swap 1 2. *)
(*     { rewrite~ updateL_last_same. *)
(*       rewrite~ updateStack_last_same. *)
(*       rewrite~ updateI_last_same. *)
(*       xrets. splits~. } *)
(*     xapps~. xapps~. *)
(*     rewrite~ updateL_last_upd. *)
(*     rewrite~ updateStack_last_upd. *)
(*     rewrite~ updateI_last_upd_lowerlevel. *)
(*     xrets. splits. *)
(*     - substs~. *)
(*     - rew_listx~. *)
(*     - rew_listx. fupdate_case. splits~. *)
(*       applys~ Forall_pred_incl. intros ? ?. fupdate_case. *)
(*     - intros x' y'. fupdate_case. subst x'. rew_set. intros ->. auto. *)
(*     - rew_listx. subst acc. applys~ termination_lemma. *)
(*       { forwards~: noduplicates_prefix. forwards~[? ?]: noduplicates_last_inv. } *)
(*       { rewrite Forall_eq_forall_mem. introx z. *)
(*         asserts~: (has_edge G x z). *)
(*         { rewrite <-out_edges_has_edge, <-Hys. rewrite <-mem_to_set. *)
(*           destruct (\< prefix _ _ \>). subst ys. rew_listx~. } *)
(*         auto_tilde. } *)
(*   } *)

(*   (* Loop precondition *) *)
(*   { rewrite~ updateL_nil. } *)

(*   (* The end of the program *) *)
(*   xpull. intros res I' ->; unpack. *)

(*   (* Terminal recursive call: prove the recursive invariants *) *)
(*   subst stack''. xapp~. *)
(*   { rew_list~. } *)
(*   { applys~ updateStack_noduplicates. } *)
(*   { applys~ L_loop_inv_step. } *)
(*   { applys~ I_loop_inv_step. } *)

(*   hpull as L'' I''. intros; unpack. hsimpl. splits~. *)
(*   intro z. rewrite <-(\<< _ <= L'' _ \>>). *)
(*   rewrite updateL_eq. case_if~. *)
(* Qed. *)
