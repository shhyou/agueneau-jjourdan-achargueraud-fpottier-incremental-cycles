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

Definition xor3 (P Q R: Prop) :=
  (P /\ ~ Q /\ ~ R) \/ (Q /\ ~ P /\ ~ R) \/ (R /\ ~ P /\ ~ Q).

Record invb
       G L M (m: mark) (source target: node)
       (visited_edge: set (node * node))
       (stack: list node) (processing: list (node * node)) :=
{
  invb_source_node: source \in nodes G;
  invb_source: M source = m;

  invb_target_node: target \in nodes G;
  invb_target: M target <> m;

  invb_stack: Forall (fun x => x \in nodes G /\ M x = m) stack;
  invb_stack_nodup: noduplicates stack;

  invb_processing: Forall (fun '(x, y) =>
         M x = m
      /\ incoming_level G L x y
    ) processing;

  invb_processing_nodup: noduplicates processing;

  invb_marked_reachable: forall x,
    M x = m -> reachable (incoming_level G L) source x;
  invb_marked_edges: forall x y,
    M x = m -> incoming_level G L x y ->
    xor3 ((x, y) \in visited_edge)
         (mem x stack)
         (mem (x, y) processing);

  invb_visited_edge: forall x y,
    (x, y) \in visited_edge -> incoming_level G L x y;

  invb_visited_edge_marked: forall x y,
    (x, y) \in visited_edge -> M x = m /\ M y = m;

  invb_visited_edge_finite:
    finite visited_edge;
}.

Lemma invb_in_stack_node : forall G L M m source target visited_edge x stack P,
  invb G L M m source target visited_edge stack P ->
  mem x stack ->
  x \in nodes G.
Proof.
  introv HI HM. lets H: invb_stack HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_node.

Lemma invb_in_stack_marked : forall G L M m source target visited_edge x stack P,
  invb G L M m source target visited_edge stack P ->
  mem x stack ->
  M x = m.
Proof.
  introv HI HM. lets H: invb_stack HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_marked.

Lemma not_mem_mkedges : forall x x' y ys,
  x <> x' ->
  ~ mem (x', y) (mkedges x ys).
Admitted.

Hint Resolve not_mem_mkedges.

Lemma mem_mkedges : forall x y ys,
  mem y ys ->
  mem (x, y) (mkedges x ys).
Admitted.

Hint Resolve mem_mkedges.

(* TODO: generalize *)
Lemma mem_to_set_incoming : forall G L x y ys,
  to_set ys = incoming_level G L x ->
  incoming_level G L x y ->
  mem y ys.
Admitted.

Hint Resolve mem_to_set_incoming.

Lemma xor3_left : forall (P Q R: Prop),
  P -> ~ Q -> ~R ->
  xor3 P Q R.
Proof. unfold xor3. tauto. Qed.

Lemma xor3_middle : forall (P Q R: Prop),
  Q -> ~ P -> ~ R ->
  xor3 P Q R.
Proof. unfold xor3. tauto. Qed.

Lemma xor3_right : forall (P Q R: Prop),
  R -> ~ P -> ~ Q ->
  xor3 P Q R.
Proof. unfold xor3. tauto. Qed.

Lemma noduplicates_mkedges : forall x ys,
  noduplicates ys ->
  noduplicates (mkedges x ys).
Admitted.

Hint Resolve noduplicates_mkedges.

Ltac branchx H :=
  let HH := fresh in
  destruct H as [HH | [HH | HH]]; (
    let H0 := fresh in
    let N1 := fresh in
    let N2 := fresh in
    destruct HH as (H0 & N1 & N2);
    rew_logic in N1; rew_logic in N2;
    unpack N1; unpack N2
  ).

Tactic Notation "branchx" :=
  match goal with H: xor3 _ _ _ |- _ => branchx H end.

Ltac xor3 :=
  match goal with
  | _: ~ ?Q, _: ~ ?R |- xor3 ?P ?Q ?R => apply~ xor3_left
  | _: ~ ?P, _: ~ ?R |- xor3 ?P ?Q ?R => apply~ xor3_middle
  | _: ~ ?P, _: ~ ?Q |- xor3 ?P ?Q ?R => apply~ xor3_right
  | _: ?P |- xor3 ?P ?Q ?R => apply~ xor3_left
  | _: ?Q |- xor3 ?P ?Q ?R => apply~ xor3_middle
  | _: ?R |- xor3 ?P ?Q ?R => apply~ xor3_right
  end.

Lemma invb_stack_pop : forall G L M m source target visited_edge x ys stack,
  to_set ys = incoming_level G L x ->
  noduplicates ys ->
  invb G L M m source target visited_edge (x :: stack) nil ->
  invb G L M m source target visited_edge stack (mkedges x ys).
Proof.
  introv Hys NDys HI. lets HI': HI. destruct HI.
  rew_listx in *. unpack.
  forwards~ [? ?]: noduplicates_cons_inv stack.
  constructor~.
  { unfold mkedges.
    enough (Forall (fun y => M x = m /\ incoming_level G L x y) ys) by admit.
    rewrite~ Forall_eq_forall_mem. }
  intros x' y ? ?. forwards~: invb_marked_edges0 x' y.
  rew_listx in *. branchx; try (branches; subst); try xor3.
  now tests~: (x = x'). now false.
Qed.

Ltac invp :=
  match goal with H: (_,_) = (_,_) |- _ => inversion H end.

Lemma invb_skip_marked : forall G L M m source target visited_edge x y ys stack,
  M x = m ->
  M y = m ->
  invb G L M m source target visited_edge stack ((x, y) :: ys) ->
  invb G L M m source target (visited_edge \u \{(x, y)}) stack ys.
Proof.
  introv Hx Hy HI.
  forwards~ [? ?]: noduplicates_cons_inv (invb_processing_nodup HI).
  constructor; try apply HI.
  { forwards~: invb_processing HI. rew_listx~ in *. tauto. }
  { assumption. }
  { intros x' y' ? ?. forwards~: invb_marked_edges HI x' y'.
    rew_set. rew_listx in *. branchx. now xor3.
    { xor3. rew_logic~. }
    { branches; subst; [invp;subst|]; xor3. rew_logic. splits~. congruence. } }
  { intros x' y' ?. rew_set in *. branches~. now apply~ HI. invp. substs.
    forwards~ [? ?]: Forall_cons_inv (invb_processing HI). tauto. }
  { intros x' y' ?. rew_set in *. branches~. now apply~ HI. invp. substs~. }
  { apply finite_union; [ apply HI | apply finite_single]. }
Qed.

Lemma invb_mark : forall G L M m source target visited_edge x y ys stack,
  incoming_level G L x y ->
  M x = m ->
  M y <> m ->
  y <> target ->
  invb G L M m source target visited_edge stack ((x, y) :: ys) ->
  invb G L (fupdate M y m) m source target (visited_edge \u \{(x, y)}) (y :: stack) ys.
Proof.
  introv Hedge Hx Hy Hytarget HI.
  constructor; try fupdate_case; try apply HI.
  { rew_listx. repeat splits~. { fupdate_case. }
    applys~ Forall_pred_incl (invb_stack HI). intros ? [? ?]. fupdate_case. }
  { apply~ noduplicates_cons; apply HI. }
  { forwards [? HF]: Forall_cons_inv (invb_processing HI).
    applys~ Forall_pred_incl HF. intros [x' y'] [? ?]. fupdate_case. }
  { forwards~ [? ?]: noduplicates_cons_inv HI. }
  { intros z Hz. fupdate_case_in Hz.
    { subst z.
      applys~ rtclosure_r x. now applys~ covariant_rtclosure HI. }
    { applys~ HI. } }
  { intros x' y' Hx' Hx'y'. rew_listx. rew_set. fupdate_case_in Hx'.
    { subst x'. apply~ xor3_middle.
      { rew_logic. tests~: (x = y);[]. splits;[|congruence].
        intro HH. forwards~: invb_visited_edge_marked HH. tauto. }
      { intro HMys. forwards~: invb_processing HI. rew_listx in *.
        unpack. forwards~: Forall_mem_inv HMys. simpl in *. unpack. false. } }
    { forwards~ Hstep: invb_marked_edges HI x' y'. rew_listx in Hstep.
      branchx.
      { apply~ xor3_left. rew_logic~. }
      { apply~ xor3_middle. rew_logic~. }
      { branches; [invp;subst x' y'|].
        { apply~ xor3_left. now rew_logic~.
          forwards~ [? ?]: noduplicates_cons_inv HI. }
        { assert ((x', y') <> (x, y)).
          { forwards~ [? ?]: noduplicates_cons_inv HI.
            intro EQ. rewrite EQ in *. false. }
          apply~ xor3_right; rew_logic~. } } } }
  { intros x' y' Hx'y'. rew_set in *. branches. now apply~ HI. invp; subst.
    forwards~ [? ?]: Forall_cons_inv (invb_processing HI). }
  { intros x' y' Hx'y'. rew_set in *. branches.
    { forwards~(?&?): invb_visited_edge_marked HI x' y'. fupdate_case; fupdate_case. }
    { invp. substs~. fupdate_case; fupdate_case. } }
  { apply finite_union; [ apply HI | apply finite_single ]. }
Qed.

Lemma invb_init : forall G L M m source target,
  source \in nodes G ->
  target \in nodes G ->
  source <> target ->
  (forall x, M x = m <-> x = source) ->
  invb G L M m source target \{} (source :: nil) nil.
Proof.
  introv Hsource Htarget Hrt HM. constructors~.
  { rewrite~ HM. }
  { intro H. rewrite~ HM in H. }
  { rew_listx~. repeat splits~. rewrite~ HM. }
  { apply noduplicates_one. }
  { rew_listx~. }
  { apply noduplicates_nil. }
  { intros x Hx. rewrite HM in Hx. subst x.
    apply rtclosure_refl. }
  { intros x y Hx Iy. rewrite HM in Hx. subst x.
    apply~ xor3_middle. rew_listx~. }
  { intros x y Hxy. rew_set in Hxy. false~. }
  { intros. rew_set in *. false~. }
  { apply finite_empty. }
Qed.

Lemma invb_complete : forall G L M m source target visited_edge,
  invb G L M m source target visited_edge nil nil ->
  forall x, reachable (incoming_level G L) source x -> M x = m.
Proof.
  introv HI.
  lets: ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
  - applys~ HI.
  - intros y z ? ? ?. lets Hedge: invb_marked_edges HI y z.
    rew_listx in Hedge.
    applys~ invb_visited_edge_marked HI y z.
    specializes Hedge __ __. branchx; [auto | false | false].
Qed.

Lemma invb_processing_notvisited : forall G L M m source target visited_edge stack x y processing,
  invb G L M m source target visited_edge stack ((x, y) :: processing) ->
  (x, y) \notin visited_edge.
Proof.
  introv HI.
  forwards~ [[? ?] ?]: Forall_cons_inv (invb_processing HI).
  forwards~ HX: invb_marked_edges HI x y. rew_listx in HX.
  branchx; [now false|now false| auto].
Qed.

Hint Resolve invb_processing_notvisited.

Definition edges_at_level G L (l: int) : set (node * node) :=
  set_st (fun '(x, y) => has_edge G x y /\ L x = l /\ L y = l).

Lemma edges_at_level_finite : forall G L l,
  finite (edges_at_level G L l).
Proof.
  intros.
  assert (edges_at_level G L l \c edges G).
  { rew_set. intros [x y]. unfold edges_at_level. rew_set. tauto. }
  eauto using finite_incl, finite_graph_edges.
Qed.

Hint Resolve edges_at_level_finite.

Definition edges_rev (S: set (node * node)) :=
  set_st (fun '(x, y) => (y, x) \in S).

Lemma edges_rev_card : forall S, card (edges_rev S) = card S.
Admitted. (* TODO: how? *)

Lemma invb_visited_edge_at_level : forall G L M m source target visited_edge stack processing,
  invb G L M m source target visited_edge stack processing ->
  (edges_rev visited_edge) \c edges_at_level G L (L source).
Proof.
  introv HI. rew_set. intros [x y].
  unfold edges_at_level, edges_rev. rew_set. intro Hxy.
  forwards~ [Hx Hy]: invb_visited_edge_marked HI y x.
  forwards~: exploit_reachable_incoming_level (invb_marked_reachable HI x).
  forwards~: exploit_reachable_incoming_level (invb_marked_reachable HI y).
  forwards~ [? ?]: invb_visited_edge HI y x.
Qed.

(******************************************************************************)

Lemma mkedges_cons : forall x y ys,
  mkedges x (y :: ys) = (x, y) :: mkedges x ys.
Admitted.

(* TODO: énoncé plus ensembliste de la post *)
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
             card visited_edge + fuel <= card (edges_at_level G L (L source))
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
         (If fuel' = -1 then
            (nat_to_Z(card visited_edge') = card visited_edge + fuel)
          else
            (card visited_edge' + fuel' = card visited_edge + fuel)) /\
         M' x = m
       ]).

  (* body of the loop *)
  { intros y ys' [stack'' fuel'] Hys.
    xpull. intros M' visited_edge' ys''.
    intros (Hinvb' & -> & Hfuel' & Hmeasure & Hvis & Hx).
    unfold ccai_normal. xapp. xmatch. xrets~. xif.
    { xbreak~. subst invfuel. splits~. case_if~. case_if~. }
    { assert (0 < fuel') by math. clear C.
      xapps. xif.
      { (* y = target *)
        subst y. xbreak~. subst invfuel. splits~. }
      xapps~. xapps. xif.
      { (* M y = m *)
        xcontinue~. subst invfuel. rewrite mkedges_cons in Hinvb'.
        splits~. applys~ invb_skip_marked x.
        case_if~. case_if~. rewrite <-Hvis.
        rewrite~ card_disjoint_union_single. apply Hinvb'.
      }
      { (* Mark y and add it to the stack *)
        xapps~. xcontinue~. rewrite mkedges_cons in Hinvb'.
        subst invfuel. splits~.
        { applys~ invb_mark. }
        { rew_listx. math. }
        { case_if~. case_if~. rewrite <-Hvis.
          rewrite~ card_disjoint_union_single. apply Hinvb'. }
        { fupdate_case. } } } }

  (* entering the loop *)
  { splits~. now applys~ invb_stack_pop. now case_if~. }

  (* the rest of the program *)
  xpull. intros ys' M' visited_edge' ys''.
  intros (Hinvb' & Hys'' & Hfuel' & Hmeasure & Hvis & Hx) Hys'.
  xmatch. xif. xrets. xif.
  { (* VB_Timeout *)
    xrets. case_if~;[]. case_if~;[]. splits~; try now apply Hinvb'.
    rewrite <-Hvis.
    rewrites~ <-(>> edges_rev_card visited_edge').
    forwards~: card_le_of_incl. applys~ invb_visited_edge_at_level.
    math.
  }
  { (* VB_Found *)
    xrets. case_if~;[]. case_if~;[]. splits; try solve [apply Hinvb'].
    branches; [| false; math ]; unpack.
    applys~ rtclosure_r x. applys~ Hinvb'. }

  case_if~; []. subst ys'.
  (* Tail-recursive call *)
  xapp~. now rew_list~.
  intros res. hpull; intros M'' (? & ? & ? & ?). hsimpl~. splits~.
  destruct~ res. case_if~.
Qed.

Hint Extern 1 (RegisterSpec visit_backward) => Provide visit_backward_spec.

(* mettre les /\ \/ tous à gauche avec le bon alignement *)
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
                  L v <= card (edges_at_level G L (L v))))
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

Hint Extern 1 (RegisterSpec backward_traversal) => Provide backward_traversal_spec.
