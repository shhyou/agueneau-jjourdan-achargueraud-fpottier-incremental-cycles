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

Require Traversal.

Open Scope set_scope.
Open Scope graph_scope.

Section Backward_traversal.

Context `{GM: GraphModel node}.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

Ltac auto_tilde ::= eauto with graph maths.

(******************************************************************************)

Definition visited M m : set node :=
  \set{ x | M x = m }.

Record invb
       G L M (m: mark) (source target: node)
       (visited_edge: set (node * node))
       (stack: list node) (processing: list (node * node))
  :=
{
  invb_trav:
    Traversal.Inv
      G (incoming_level G L) source \{target}
      (visited M m) visited_edge
      stack processing;

  invb_visited_edge_finite:
    finite visited_edge;
}.

(******************************************************************************)
(* Hints *)

Hint Resolve invb_trav.

Lemma visited_prove : forall M m x,
  x \in visited M m ->
  M x = m.
Proof. introv H. unfold visited in H. set_prove. Qed.

Hint Resolve visited_prove.

Lemma invb_target_notmarked : forall G L M m source target visited_edge stack processing,
  invb G L M m source target visited_edge stack processing ->
  M target <> m.
Proof.
  introv HI. forwards~ HT: Traversal.Inv_target HI.
  rew_set in HT. applys~ HT. set_prove.
Qed.

Hint Resolve invb_target_notmarked.

(******************************************************************************)

Lemma invb_stack_pop : forall G L M m source target visited_edge x ys stack,
  to_set ys = incoming_level G L x ->
  noduplicates ys ->
  invb G L M m source target visited_edge (x :: stack) nil ->
  invb G L M m source target visited_edge stack (mkedges x ys).
Proof.
  introv Hys NDys HI. constructor; [| apply HI]. apply~ Traversal.Inv_stack_pop.
Qed.

Lemma invb_skip_marked : forall G L M m source target visited_edge x y ys stack,
  M y = m ->
  invb G L M m source target visited_edge stack ((x, y) :: ys) ->
  invb G L M m source target (visited_edge \u \{(x, y)}) stack ys.
Proof.
  introv Hy HI.
  constructor.
  { apply~ Traversal.Inv_visit_edge_stop_visited. }
  { apply finite_union; [ apply HI | apply finite_single ]. }
Qed.

Lemma invb_mark : forall G L M m source target visited_edge x y ys stack,
  incoming_level G L x y ->
  M y <> m ->
  y <> target ->
  invb G L M m source target visited_edge stack ((x, y) :: ys) ->
  invb G L (fupdate M y m) m source target (visited_edge \u \{(x, y)}) (y :: stack) ys.
Proof.
  introv Hedge Hy Hytarget HI.
  constructor.
  { equates 4. applys~ Traversal.Inv_visit_edge_continue (visited M m).
    unfold visited. rew_set. intro z. rew_set. fupdate_case; subst; tauto. }
  { apply finite_union; [ apply HI | apply finite_single ]. }
Qed.

Lemma invb_init : forall G L M m source target,
  source \in nodes G ->
  target \in nodes G ->
  source <> target ->
  (forall x, M x = m <-> x = source) ->
  invb G L M m source target \{} (source :: nil) nil.
Proof.
  introv Hsource Htarget Hrt HM. constructors.
  { equates 4. applys~ Traversal.Inv_init.
    { intros. splits~. }
    { unfold visited. rew_set. tauto. } }
  { apply finite_empty. }
Qed.

Lemma invb_complete : forall G L M m source target visited_edge,
  invb G L M m source target visited_edge nil nil ->
  forall x, reachable (incoming_level G L) source x -> M x = m.
Proof.
  introv HI. applys~ Traversal.Inv_complete HI.
Qed.

(******************************************************************************)

Definition swap : node*node -> node*node :=
  fun '(x, y) => (y, x).

Lemma swap_inj : LibOperation.injective swap.
Proof. intros [u v] [u' v'] ?. simpl in *. congruence. Qed.

Definition edges_rev (S: set (node * node)) :=
  image swap S.

Lemma edges_rev_card : forall S,
  finite S ->
  card (edges_rev S) = card S.
Proof. introv FS. applys~ injective_image_card. apply swap_inj. Qed.

Lemma edges_rev_eq : forall S x y,
  (x, y) \in edges_rev S = (y, x) \in S.
Proof.
  intros. unfold edges_rev, image, swap. rew_set.
  rew_logic. splits~. intros [[? ?] [? ?]].  congruence.
Qed.

Lemma invb_visited_edge_at_level : forall G L M m source target visited_edge stack processing,
  invb G L M m source target visited_edge stack processing ->
  (edges_rev visited_edge) \c coacc_edges_at_level G L (L source) source.
Proof.
  introv HI. rew_set. intros [x y].
  unfold coacc_edges_at_level, edges_at_level, coacc_edges. rew_set. intro Hxy.
  rewrite edges_rev_eq in Hxy.
  forwards~ [Hx Hy]: Traversal.Inv_visited_edges_visited HI y x.
  forwards~: exploit_reachable_incoming_level (Traversal.Inv_visited_reachable (invb_trav HI) x).
  forwards~: exploit_reachable_incoming_level (Traversal.Inv_visited_reachable (invb_trav HI) y).
  forwards~ ?: Traversal.Inv_visited_edges_edge HI y x.
  splits~. tauto.
Qed.

(******************************************************************************)

Lemma visit_backward_spec :
  forall (g: loc) G L M I E,
  forall (source target: node) (m: mark) (fuel: int) visited_edge (stack: list node),
    0 <= fuel ->
    Inv G L I E ->
    invb G L M m source target visited_edge stack nil ->
    app visit_backward [g target m fuel stack]
      PRE (g ~> GraphImpl G L M I E)
      POST (fun (res: visit_backward_result_) =>
        Hexists M', g ~> GraphImpl G L M' I E \*
        \[ (forall x, M' x = m -> reachable (incoming_level G L) source x) /\
           M' target <> m /\
           M' source = m /\
           match res with
           | VB_Found =>
             reachable (incoming_level G L) source target
           | VB_Complete =>
             forall x, reachable (incoming_level G L) source x -> M' x = m
           | VB_Timeout =>
             card visited_edge + fuel <= card (coacc_edges_at_level G L (L source) source)
           end
        ]
      ).
Proof.
  introv. sets_eq measure: (fuel + length stack). gen M visited_edge fuel stack.
  induction_wf IH: (downto (-1)) measure. hide IH.
  introv -> Hfuel HInv Hinvb.
  xcf. xmatch_no_intros.
  { (* VB_Complete *)
    intros ->. xrets. splits~; try apply Hinvb. applys~ invb_complete. }

  intros x stack' ->.
  Transparent node. fold node in *. (*??*) Global Opaque node.
  xcleanpat. xapp~ as ys. intros [incoming_nodup Hincoming].
  rewrites~ (>> Inv_incoming) in Hincoming.
  xfun as ifoldf. hide Sifoldf. xlet as [[stack'' fuel'] continue].

  (* Loop invariant for ifold *)
  sets invfuel : (fun (continue: bool) fuel =>
    if continue then 0 <= fuel
    else (mem target ys /\ 0 <= fuel) \/ fuel = -1
  ).
  xapp_spec~ ifold_remaining_spec
    (fun (ys': list node) '(stack'', fuel') (continue: bool) =>
      Hexists M' visited_edge' ys'', g ~> GraphImpl G L M' I E \*
      \[ invb G L M' m source target visited_edge' stack'' (mkedges x ys'') /\
         (if continue then ys'' = ys' else True) /\
         invfuel continue fuel' /\
         fuel' + length stack'' <= fuel + length stack' /\
         finite visited_edge' /\
         (If fuel' = -1 then
            (nat_to_Z(card visited_edge') = card visited_edge + fuel)
          else
            (card visited_edge' + fuel' = card visited_edge + fuel)) /\
         M' x = m
       ]).

  (* body of the loop *)
  { intros y ys' [stack'' fuel'] Hys.
    xpull. intros M' visited_edge' ys''.
    intros (Hinvb' & -> & Hfuel' & Hmeasure & Hf & Hvis & Hx).
    unfold ccai_normal. xapp. xmatch. xrets~. xif.
    { xbreak~. subst invfuel. splits~. case_if~. case_if~. }
    { assert (0 < fuel') by math. clear C.
      xapps. xif.
      { (* y = target *)
        subst y. xbreak~. subst invfuel. splits~. }
      xapps~. xapps. xif.
      { (* M y = m *)
        xcontinue~. subst invfuel. rewrite mkedges_cons in Hinvb'.
        split. applys~ invb_skip_marked x. splits~.
        { apply~ finite_union. apply~ finite_single. }
        { case_if~. case_if~. rewrite <-Hvis.
          rewrite~ card_disjoint_union_single. } }
      { (* Mark y and add it to the stack *)
        xapps~. xcontinue~. rewrite mkedges_cons in Hinvb'.
        subst invfuel. split. applys~ invb_mark. splits~.
        { rew_listx. math. }
        { apply~ finite_union. apply~ finite_single. }
        { case_if~. case_if~. rewrite <-Hvis.
          rewrite~ card_disjoint_union_single. }
        { fupdate_case. } } } }

  (* entering the loop *)
  { split. now applys~ invb_stack_pop. splits~. apply~ Hinvb. case_if~. }

  (* the rest of the program *)
  xpull. intros ys' M' visited_edge' ys''.
  intros (Hinvb' & Hys'' & Hfuel' & Hmeasure & Hf & Hvis & Hx) Hys'.
  xmatch. xif. xrets. xif.
  { (* VB_Timeout *)
    xrets. case_if~;[]. case_if~;[]. splits~; try now apply Hinvb'.
    rewrite <-Hvis.
    rewrites~ <-(>> edges_rev_card visited_edge').
    rewrite <-to_nat_le_nat_le, !to_nat_nat by math.
    applys~ card_le_of_incl. applys~ invb_visited_edge_at_level.
  }
  { (* VB_Found *)
    xrets. case_if~;[]. case_if~;[]. splits~; try solve [apply Hinvb'].
    branches; [| false; math ]; unpack.
    applys~ rtclosure_r x. applys~ Hinvb'. }

  case_if~; []. subst ys'.
  (* Tail-recursive call *)
  xapp~. now rew_list~.
  intros res. hpull; intros M'' (? & ? & ? & ?). hsimpl~. splits~.
  destruct~ res. case_if~.
Qed.

Hint Extern 1 (RegisterSpec visit_backward) => Provide visit_backward_spec.

Lemma backward_traversal_spec :
  forall (g: loc) G L M E (v w: node),
  v <> w ->
  v \in nodes G ->
  w \in nodes G ->
  L w <= L v ->
  app backward_traversal [g v w]
    PRE (g ~> Graph G L M E)
    POST (fun (res: backward_traversal_result_) =>
      Hexists M',
        g ~> Graph G L M' E \*
        \[ match res with
           | B_Found => reachable (has_edge G) w v
           | B_Done => L v = L w /\ ~ reachable (has_edge G) w v
           | B_Continue new_w_level visited_mark =>
             M' v = visited_mark
             /\ M' w <> visited_mark
             /\ (forall x,
                    M' x = visited_mark ->
                    L x = L v /\ reachable (has_edge G) x v)
             /\ ((L w < L v /\
                  new_w_level = L v /\
                  (forall x,
                      L x = L v ->
                      reachable (has_edge G) x v ->
                      M' x = visited_mark))
                 \/
                 (new_w_level = L v + 1 /\
                  L v <= card (coacc_edges_at_level G L (L v) v)))
           end
        ]
    ).
Proof.
  introv Hvw Hv Hw Hlevels. xcf. xopen g. xpull. intros I HInv.
  xapp as freshmark. intros Hfreshmark.
  xapps~. xapps~.
  xapp~ as visit_res.
  { forwards~: Inv_levels HInv v. }
  { apply~ invb_init. intro x. fupdate_case. tauto.
    iff HH; now false~. }
  intros M' (Hmarked & Hw_nomark & Hv_mark & Hres). xmatch.
  { (* visit_res = VB_Found *)
    xclose~ g. xrets.
    apply use_path_reverse. eapply covariant_rtclosure; [| apply Hres].
    rel_crush. }
  { (* visit_res = VB_Timeout *)
    xcleanpat. xclose~ g. xrets~. splits~.
    intros. applys~ exploit_reachable_incoming_level. }
  { (* visit_res = VB_Complete *)
    xcleanpat. xapps~. xrets. xif.
    { (* L w = L v *)
      xclose~ g. xrets~. splits~.
      intro Hpath. forwards~: prove_path_reverse Hpath. forwards~: Hres w.
      applys~ Inv_reachable_same_level. }
    { (* L w <> L v *)
      xclose~ g. xrets~. splits~.
      { intros. applys~ exploit_reachable_incoming_level. }
      { left. splits~. intros. forwards~: Inv_reachable_same_level. } } }
Qed.

End Backward_traversal.

Hint Extern 1 (RegisterSpec backward_traversal) => Provide backward_traversal_spec.
