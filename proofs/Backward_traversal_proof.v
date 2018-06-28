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

Record invb
       G L M (m: mark) (source target: node)
       (stack: list node) (processing: list node) :=
{
  invb_source_node: source \in nodes G;
  invb_source: M source = m;

  invb_target_node: target \in nodes G;
  invb_target: M target <> m;

  invb_stack: Forall (fun x => x \in nodes G /\ M x = m) stack;

  invb_marked_reachable: forall x,
    M x = m -> reachable (incoming_src_marked G L M m) source x;
  invb_marked_edges: forall x y,
    M x = m -> incoming_level G L x y ->
    M y = m \/ mem x stack \/ mem y processing;
}.

Lemma invb_in_stack_node : forall G L M m source target x stack P,
  invb G L M m source target stack P ->
  mem x stack ->
  x \in nodes G.
Proof.
  introv HI HM. lets H: invb_stack HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_node.

Lemma invb_in_stack_marked : forall G L M m source target x stack P,
  invb G L M m source target stack P ->
  mem x stack ->
  M x = m.
Proof.
  introv HI HM. lets H: invb_stack HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_marked.

Lemma invb_processing_weaken : forall G L M m source target stack P P',
  suffix P' P ->
  invb G L M m source target stack P' ->
  invb G L M m source target stack P.
Proof.
  introv HP HI. constructor; try apply HI.
  intros x y ? ?. forwards~ Hedge: invb_marked_edges HI.
  lets: suffix_mem y HP. tauto.
Qed.

Lemma invb_stack_pop : forall G L M m source target x ys stack,
  to_set ys = incoming_level G L x ->
  invb G L M m source target (x :: stack) nil ->
  invb G L M m source target stack ys.
Proof.
  introv Hys HI. lets HI': HI. destruct HI.
  rew_listx in *. unpack. constructor~.
  intros x' y ? ?. forwards~: invb_marked_edges0 x' y.
  rew_listx in *. repeat branches; try tauto.
  { subst x'. right. right. rewrites mem_to_set. rewrite~ Hys. }
Qed.

Lemma invb_skip_marked : forall G L M m source target x y ys stack,
  M y = m ->
  invb G L M m source target stack (y :: ys) ->
  invb G L M m source target stack ys.
Proof.
  introv Hedge Hy HI. constructor; try apply HI.
  intros x' y' ? ?. forwards~: invb_marked_edges HI x' y'.
  repeat branches; try tauto.
  tests~: (y' = y); [].
  right. right. rew_listx in *. tauto.
Qed.

Lemma invb_mark : forall G L M m source target x y ys stack,
  incoming_level G L x y ->
  M x = m ->
  y <> target ->
  invb G L M m source target stack (y :: ys) ->
  invb G L (fupdate M y m) m source target (y :: stack) ys.
Proof.
  introv Hedge Hx Hytarget HI.
  constructor; try fupdate_case; try apply HI.
  { rew_listx. repeat splits~. { fupdate_case. }
    applys~ Forall_pred_incl (invb_stack HI). intros ? [? ?]. fupdate_case. }
  { intros z Hz. fupdate_case_in Hz.
    { subst z.
      applys~ rtclosure_r x. now applys~ covariant_rtclosure HI.
      unfold incoming_src_marked, inter, src_marked. splits~. fupdate_case. }
    { applys~ covariant_rtclosure HI. } }
  { intros x' y' Hx' Hx'y'. rew_listx. fupdate_case_in Hx'.
    fupdate_case.
    forwards~: invb_marked_edges HI x' y'. repeat branches; try tauto.
    right. right. rew_listx~ in *. branches~. false~. }
Qed.

Lemma invb_init : forall G L M m source target,
  source \in nodes G ->
  target \in nodes G ->
  source <> target ->
  (forall x, M x = m <-> x = source) ->
  invb G L M m source target (source :: nil) nil.
Proof.
  introv Hsource Htarget Hrt HM. constructors~.
  { rewrite~ HM. }
  { intro H. rewrite~ HM in H. }
  { rew_listx~. repeat splits~. rewrite~ HM. }
  { intros x Hx. rewrite HM in Hx. subst x.
    apply rtclosure_refl. }
  { intros x y Hx Iy. rewrite HM in Hx. subst x. autos~. }
Qed.

Lemma invb_complete : forall G L M m source target,
  invb G L M m source target nil nil ->
  forall x, reachable (incoming_level G L) source x -> M x = m.
Proof.
  introv HI.
  lets: ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
  - applys~ HI.
  - intros y z ? ? ?. lets Hedge: invb_marked_edges HI y z.
    rew_listx in Hedge. tauto.
Qed.

(******************************************************************************)

(* TODO: énoncé plus ensembliste de la post *)
Lemma visit_backward_spec :
  forall (g: loc) G L M I E,
  forall (source target: node) (m: mark) (fuel: int) (stack: list node),
    0 <= fuel ->
    Inv G L I E ->
    invb G L M m source target stack nil ->
    app visit_backward [g target m fuel stack]
      PRE (g ~> GraphImpl G L M I E)
      POST (fun (res: visit_backward_result_) =>
        Hexists M', g ~> GraphImpl G L M' I E \*
        \[ (forall x, M' x = m -> reachable (incoming_src_marked G L M' m) source x) /\
           M' target <> m /\
           match res with
           | VB_Found =>
             reachable (incoming_src_marked G L M' m) source target
           | VB_Complete =>
             forall x, reachable (incoming_level G L) source x -> M' x = m
           | VB_Timeout =>
             True
           end
        ]
      ).
Proof.
  introv. sets_eq measure: (fuel + length stack). gen M fuel stack.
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
      Hexists M', g ~> GraphImpl G L M' I E \*
      \[ invb G L M' m source target stack'' (if continue then ys' else ys) /\
         invfuel continue fuel' /\
         fuel' + length stack'' <= fuel + length stack' /\
         M' x = m
       ]).

  (* body of the loop *)
  { intros y ys' [stack'' fuel'] Hys.
    xpull. intros M' (Hinvb' & Hfuel' & Hmeasure & Hx).
    unfold ccai_normal. xapp. xmatch. xrets~. xif.
    { xbreak~. subst invfuel. splits~. applys~ invb_processing_weaken. }
    { assert (0 < fuel') by math. clear C.
      xapps. xif.
      { (* y = target *)
        subst y. xbreak~. subst invfuel. splits~. applys~ invb_processing_weaken. }
      xapps~. xapps. xif.
      { (* M y = m *)
        xcontinue~. subst invfuel. splits~. applys~ invb_skip_marked. }
      { (* Mark y and add it to the stack *)
        xapps~. xcontinue~. subst invfuel. splits~.
        { applys~ invb_mark. }
        { rew_listx. math. }
        { fupdate_case. } } } }

  (* entering the loop *)
  { splits~. applys~ invb_stack_pop. }

  (* the rest of the program *)
  xpull. intros ys' M' (Hinvb' & Hfuel' & Hmeasure & Hx) Hys'.
  xmatch. xif. xrets. xif.
  { (* VB_Timeout *)
    xrets. case_if~; []. splits~; apply Hinvb'. }
  { (* VB_Found *)
    xrets. case_if~; []. splits; try solve [apply Hinvb'].
    branches; [| false; math ]; unpack.
    applys rtclosure_r x. applys~ Hinvb'. unfolds~ incoming_src_marked, inter. }

  case_if~; []. subst ys'.
  (* Tail-recursive call *)
  xapp~. rew_list~.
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
             (forall x,
                 M' x = visited_mark ->
                 L x = L v /\ reachable (has_edge G) x v)
             /\
             ((L w < L v /\
               new_w_level = L v /\
               (forall x,
                 L x = L v ->
                 reachable (has_edge G) x v ->
                 M' x = visited_mark))
              \/
              (new_w_level = L v + 1))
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
  intros M' (Hmarked & Hw_nomark & Hres). xmatch.
  { (* visit_res = VB_Found *)
    xclose~ g. xrets.
    unfold incoming_marked in *.
    forwards~ [HH _]: rtclosure_inter.
    apply use_path_reverse. eapply covariant_rtclosure; [| apply HH].
    rel_crush. }
  { (* visit_res = VB_Timeout *)
    xcleanpat. xclose~ g. xrets~. splits~.
    intros. applys~ exploit_reachable_incoming_src_marked. }
  { (* visit_res = VB_Complete *)
    xcleanpat. xapps~. xrets. xif.
    { (* L w = L v *)
      xclose~ g. xrets~. splits~.
      intro Hpath. forwards~: prove_path_reverse Hpath. forwards~: Hres.
      applys~ Inv_reachable_same_level. }
    { (* L w <> L v *)
      xclose~ g. xrets~. splits~.
      { intros. applys~ exploit_reachable_incoming_src_marked. }
      { left. splits~. intros. forwards~: Inv_reachable_same_level. } } }
Qed.

Hint Extern 1 (RegisterSpec backward_traversal) => Provide backward_traversal_spec.
