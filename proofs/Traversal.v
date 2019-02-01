Set Implicit Arguments.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation LibTactics LibLogic.

Require Import TLCBuffer LibRelationExtra LibTacticsExtra.
Require Import GraphModel Paths.

Open Scope set_scope.
Open Scope graph_scope.

Local Ltac auto_tilde ::= eauto with graph maths.

(******************************************************************************)

Section Traversal.

Context {vertex} `{GM: GraphModel vertex}.

Record Inv
       (G: graph vertex) (edge: vertex -> vertex -> Prop)
       (source: vertex) (target: set vertex)
       (visited: set vertex) (visited_edges: set (vertex * vertex))
       (stack: list vertex) (processing: list (vertex * vertex))
  :=
{
  Inv_source: source \in visited;
  Inv_target: target \# visited;

  Inv_visited: visited \c vertices G;

  Inv_visited_edges_edge: forall x y,
    (x, y) \in visited_edges -> edge x y;

  Inv_visited_edges_visited: forall x y,
    (x, y) \in visited_edges -> x \in visited /\ y \in visited;

  Inv_stack: Forall (fun x => x \in visited) stack;

  Inv_stack_nodup: noduplicates stack;

  Inv_processing: Forall (fun '(x, y) =>
         x \in visited
      /\ edge x y
    ) processing;

  Inv_processing_nodup: noduplicates processing;

  Inv_visited_reachable: forall x,
    x \in visited -> reachable edge source x;

  Inv_visited_edge: forall x y,
    x \in visited -> edge x y ->
    xor3 ((x, y) \in visited_edges)
         (mem x stack)
         (mem (x, y) processing);

  Inv_edge: forall x y,
    edge x y -> x \in vertices G /\ y \in vertices G;
}.

(******************************************************************************)

Lemma Inv_visited_is_vertex :
  forall (G: graph vertex) edge source target visited visited_edges stack processing x,
  Inv G edge source target visited visited_edges stack processing ->
  x \in visited ->
  x \in vertices G.
Proof.
  introv HI Hx.
  forwards~ HH: Inv_visited HI. rew_set in HH. applys~ HH.
Qed.

Lemma Inv_in_stack_visited :
  forall (G: graph vertex) edge source target visited visited_edges stack processing x,
  Inv G edge source target visited visited_edges stack processing ->
  mem x stack ->
  x \in visited.
Proof.
  introv HI HM. lets H: Inv_stack HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve Inv_in_stack_visited.

Lemma Inv_in_processing_source_visited :
  forall (G: graph vertex) edge source target visited visited_edges stack processing x y,
  Inv G edge source target visited visited_edges stack processing ->
  mem (x, y) processing ->
  x \in visited.
Proof.
  introv HI HM. lets H: Inv_processing HI.
  forwards~: Forall_mem_inv H. simpl in *. tauto.
Qed.

Hint Resolve Inv_in_processing_source_visited.

Lemma Inv_in_processing_is_edge :
  forall (G: graph vertex) edge source target visited visited_edges stack processing x y,
  Inv G edge source target visited visited_edges stack processing ->
  mem (x, y) processing ->
  edge x y.
Proof.
  introv HI HM. lets H: Inv_processing HI.
  forwards~: Forall_mem_inv H. simpl in *. tauto.
Qed.

Lemma Inv_visited_in_processing_notin_stack :
  forall (G: graph vertex) edge source target visited visited_edges stack processing x y,
  Inv G edge source target visited visited_edges stack processing ->
  x \in visited ->
  mem (x, y) processing ->
  ~ mem x stack.
Proof.
  introv HI Hx HM. forwards~: Inv_visited_edge HI x y.
  applys~ Inv_in_processing_is_edge. branchx; tauto.
Qed.

Hint Resolve Inv_visited_in_processing_notin_stack.

Lemma Inv_visited_in_processing_notin_visited_edges :
  forall (G: graph vertex) edge source target visited visited_edges stack processing x y,
  Inv G edge source target visited visited_edges stack processing ->
  mem (x, y) processing ->
  (x, y) \notin visited_edges.
Proof.
  introv HI HM. forwards~: Inv_visited_edge HI x y.
  applys~ Inv_in_processing_is_edge. branchx; tauto.
Qed.

Hint Resolve Inv_visited_in_processing_notin_visited_edges.

Lemma Inv_stack_pop :
  forall (G: graph vertex) edge source target visited visited_edges stack x ys,
  to_set ys = edge x -> (* XX *)
  noduplicates ys ->
  Inv G edge source target visited visited_edges (x :: stack) nil ->
  Inv G edge source target visited visited_edges stack (mkedges x ys).
Proof.
  introv Hys NDys HI.
  constructor~; try now apply HI.
  { forwards~: Forall_cons_inv (Inv_stack HI). tauto. }
  { forwards~: Inv_stack_nodup. forwards~ [? ?]: noduplicates_cons_inv stack. }
  { apply Forall_map. rewrite Forall_eq_forall_mem. intros y Hy. splits~;[].
    rewrite mem_to_set in Hy. rewrite Hys in Hy. apply Hy. (* XX *) }
  { intros x' y Hx' Hx'y. forwards~: Inv_visited_edge HI x' y. rew_listx in *.
    forwards~ [? ?]: noduplicates_cons_inv stack; [now apply HI|].
    branchx.
    { xor3. }
    { branches; subst.
      { apply~ xor3_right. apply mem_mkedges.
        rewrite mem_to_set. rewrite Hys. apply Hx'y. (* XX *) }
      { xor3. apply not_mem_mkedges. tests~: (x = x'). } }
    { xor3. false. } }
Qed.

Lemma Inv_visit_edge_stop_low :
  forall (G: graph vertex) (edge: vertex -> vertex -> Prop) source target visited visited_edges stack x y ys,
  y \notin target ->
  (y \notin visited -> forall y',
      edge y y' ->
      xor3 ((y, y') \in visited_edges)
           (mem y stack)
           (mem (y, y') ys)) ->
  Inv G edge source target visited visited_edges stack ((x, y) :: ys) ->
  Inv G edge source target
      (visited \u \{y})
      (visited_edges \u \{(x,y)})
      stack ys.
Proof.
  introv Hy Hystep HI.
  constructor~; try now apply HI.
  { rew_set. forwards~: Inv_source. }
  { rew_set. intro z. rew_set. forwards~ HH: Inv_target.
    rew_set in HH. intros. specializes HH z __. branches; subst; try tauto.
    apply~ Hy. (* ugh *) }
  { forwards~ HH: Inv_visited. rew_set in HH. rew_set. intro z.
    rew_set. intros. branches. now specializes HH z __. subst.
    applys~ Inv_edge HI x y. applys~ Inv_in_processing_is_edge. }
  { intros x' y' Hx'y'. rew_set in Hx'y'. branches.
    applys~ HI. invp; subst. applys~ Inv_in_processing_is_edge. }
  { intros x' y' Hx'y'. rew_set in Hx'y'. rew_set. branches.
    { forwards~ [? ?]: Inv_visited_edges_visited HI x' y'. }
    { invp; subst. splits~. } }
  { applys~ Forall_pred_incl. applys~ Inv_stack. intros ? ?. set_prove. }
  { forwards~ [[? ?] ?]: Forall_cons_inv (Inv_processing HI).
    applys~ Forall_pred_incl. intros [? ?] ?. set_prove. }
  { forwards~: noduplicates_cons_inv (Inv_processing_nodup HI). tauto. }
  { intros z Hz. rew_set in Hz. branches.
    now applys~ Inv_visited_reachable. subst z.
    apply rtclosure_r with x. applys~ Inv_visited_reachable.
    applys~ Inv_in_processing_is_edge. }
  { intros x' y' Hx' Hx'y'. rew_set in Hx'.
    destruct (or_inv_classic_l Hx') as [?|[? ?]].
    { forwards~: Inv_visited_edge HI x' y'. rew_listx in *. rew_set. branchx.
      { xor3. }
      { xor3. rew_logic~. }
      { branches. invp; subst.
        { applys~ xor3_left. forwards~: Inv_processing_nodup HI.
          forwards~ [? ?]: noduplicates_cons_inv. }
        { xor3. rew_logic~. splits~.
          forwards~ [? ?]: noduplicates_cons_inv (Inv_processing_nodup HI).
          congruence. } } }
    { subst x'. specializes Hystep y' __. rew_set. branchx; xor3. } }
Qed.

Lemma Inv_visit_edge_stop_visited :
  forall G (edge: vertex -> vertex -> Prop) source target visited visited_edges stack x y ys,
  y \in visited ->
  Inv G edge source target visited visited_edges stack ((x, y) :: ys) ->
  Inv G edge source target
      visited
      (visited_edges \u \{(x,y)})
      stack ys.
Proof.
  introv Hy HI.
  forwards~: Inv_visit_edge_stop_low HI.
  { forwards~ HT: Inv_target HI. rew_set in *. specializes HT y. firstorder. }
  { firstorder. }
  { asserts_rewrite~ (visited \u \{y} = visited) in *.
    rew_set. intro. rew_set. split; try tauto. intros [?|?]; subst; tauto. }
Qed.

Lemma Inv_visit_edge_stop_noedge :
  forall G (edge: vertex -> vertex -> Prop) source target visited visited_edges stack x y ys,
  y \notin target ->
  (forall y', ~ edge y y') ->
  Inv G edge source target visited visited_edges stack ((x, y) :: ys) ->
  Inv G edge source target
      (visited \u \{y})
      (visited_edges \u \{(x,y)})
      stack ys.
Proof.
  introv HT Hy HI.
  forwards~: Inv_visit_edge_stop_low HI. firstorder.
Qed.

(* XX: copy paste from above *)
Lemma Inv_visit_edge_continue :
  forall G (edge: vertex -> vertex -> Prop) source target visited visited_edges stack x y ys,
  y \notin target ->
  y \notin visited ->
  Inv G edge source target visited visited_edges stack ((x, y) :: ys) ->
  Inv G edge source target
      (visited \u \{y})
      (visited_edges \u \{(x,y)})
      (y :: stack) ys.
Proof.
  introv Hy HyV HI.
  constructor~; try now apply HI.
  { rew_set. forwards~: Inv_source. }
  { rew_set. intro z. rew_set. forwards~ HH: Inv_target.
    rew_set in HH. intros. specializes HH z __. branches; subst; try tauto.
    apply~ Hy. (* ugh *) }
  { forwards~ HH: Inv_visited. rew_set in HH. rew_set. intro z.
    rew_set. intros. branches. now specializes HH z __. subst.
    applys~ Inv_edge HI x y. applys~ Inv_in_processing_is_edge. }
  { intros x' y' Hx'y'. rew_set in Hx'y'. branches.
    applys~ HI. invp; subst. applys~ Inv_in_processing_is_edge. }
  { intros x' y' Hx'y'. rew_set in Hx'y'. rew_set. branches.
    { forwards~ [? ?]: Inv_visited_edges_visited HI x' y'. }
    { invp; subst. splits~. } }
  { rew_listx. splits.
    { rew_set. tauto. }
    { applys Forall_pred_incl. applys~ Inv_stack. intros ? ?. set_prove. } }
  { apply~ noduplicates_cons. apply HI. }
  { forwards~ [[? ?] ?]: Forall_cons_inv (Inv_processing HI).
    applys~ Forall_pred_incl. intros [? ?] ?. set_prove. }
  { forwards~: noduplicates_cons_inv (Inv_processing_nodup HI). tauto. }
  { intros z Hz. rew_set in Hz. branches.
    now applys~ Inv_visited_reachable. subst z.
    apply rtclosure_r with x. applys~ Inv_visited_reachable.
    applys~ Inv_in_processing_is_edge. }
  { intros x' y' Hx' Hx'y'. rew_set in Hx'.
    destruct (or_inv_classic_l Hx') as [?|[? ?]]; clear Hx'.
    { forwards~: Inv_visited_edge HI x' y'. rew_listx in *. rew_set.
      branchx.
      { applys~ xor3_left. rew_logic~. splits~. intros ->. autos~. }
      { applys~ xor3_middle. rew_logic~. }
      { branches.
        { invp; subst. applys~ xor3_left.
          { rew_logic~. splits~. intros ->. autos~. }
          { forwards~ [? ?]: noduplicates_cons_inv (Inv_processing_nodup HI). } }
        { applys~ xor3_right.
          { rew_logic~. splits~.
            forwards~ [? ?]: noduplicates_cons_inv (Inv_processing_nodup HI).
            congruence. }
          { rew_logic~. splits~. intros ->. autos~. } } } }
    { subst x'. rew_listx. rew_set. applys~ xor3_middle. rew_logic. splits.
      { intros ?. forwards~ [? ?]: Inv_visited_edges_visited HI y y'. }
      { forwards~ [? ?]: noduplicates_cons_inv (Inv_processing_nodup HI).
        tests~: (x = y). congruence. } } }
Qed.

Lemma Inv_init :
  forall G (edge: vertex -> vertex -> Prop) source target,
  source \notin target ->
  source \in vertices G ->
  (forall x y, edge x y -> x \in vertices G /\ y \in vertices G) ->
  Inv G edge source target \{source} \{} (source :: nil) nil.
Proof.
  introv HT.
  constructor~; try set_prove.
  { rew_set. intros. rew_set in *. subst. autos~. }
  { rew_listx~. set_prove. }
  { apply~ noduplicates_one. }
  { rew_listx~. }
  { apply~ noduplicates_nil. }
  { intros z Hz. rew_set in Hz. subst. apply rtclosure_refl. }
  { intros x y Hx Hxy. rew_set in Hx. subst x. applys~ xor3_middle. rew_listx~. }
Qed.

Lemma Inv_complete :
  forall G (edge: vertex -> vertex -> Prop) source target visited visited_edge,
  Inv G edge source target visited visited_edge nil nil ->
  forall x, reachable edge source x -> x \in visited.
Proof.
  introv HI.
  lets: ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
  - applys~ HI.
  - intros y z ? ? ?. lets Hedge: Inv_visited_edge HI y z.
    rew_listx in Hedge.
    applys~ Inv_visited_edges_visited HI y z.
    specializes Hedge __ __. branchx; [auto | false | false].
Qed.

End Traversal.

Hint Resolve Inv_visited_is_vertex.
Hint Resolve Inv_source.
Hint Resolve Inv_in_stack_visited.
Hint Resolve Inv_in_processing_source_visited.
Hint Resolve Inv_visited_in_processing_notin_stack.
Hint Resolve Inv_visited_in_processing_notin_visited_edges.
