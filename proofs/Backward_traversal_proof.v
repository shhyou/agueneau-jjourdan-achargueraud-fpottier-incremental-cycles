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

Axiom ifold_spec : forall A (l: list A) B (acc: B) Inv,
  InterruptibleFold Simple_sparse_ml.ifold
    (@ccai_normal A B)
    (* permitted sequences of visited elements *)
    (fun visited => prefix visited l)
    (* complete sequences of visited elements *)
    (fun visited => visited = l)
    Inv (fun (_: list A) => \[]) (fun (_: list A) => \[]).

Hint Extern 1 (RegisterSpec Simple_sparse_ml.ifold) =>
  Provide ifold_spec.

(******************************************************************************)

Definition without (continue: bool) (ys' ys: list node): set node :=
  if continue then
    \set{ y | mem y ys /\ ~ mem y ys' }
  else
    to_set ys.

Lemma without_false_incl : forall continue ys' ys'' ys,
  without continue ys' ys \c without false ys'' ys.
Proof.
  intros. unfold without. case_if.
  { rew_set. intro. rew_set. tauto. }
  { apply incl_refl. }
Qed.

Hint Resolve without_false_incl.

Lemma without_step : forall x ys' y ys,
  x <> y ->
  x \in without true ys' ys ->
  x \in without true (ys' & y) ys.
Proof.
  introv Hxy HW. unfold without in *. rew_set in *. rew_listx.
  rew_logic. tauto.
Qed.

Lemma without_everything : forall ys,
  without true ys ys = \{}.
Proof.
  intros. unfold without. rew_set. intro. rew_set. tauto.
Qed.

(******************************************************************************)

Record invb
       G L M (m: mark) (root target: node)
       (stack: list node) (without: set node) :=
{
  invb_root_node: root \in nodes G;
  invb_root: M root = m;

  invb_target_node: target \in nodes G;
  invb_target: M target <> m;

  invb_stack_node: Forall (fun x => x \in nodes G) stack;
  invb_stack: Forall (fun x => M x = m) stack;

  invb_marked_reachable: forall x,
    M x = m -> reachable (incoming_src_marked G L M m) root x;
  invb_marked_edges: forall x y,
    M x = m -> incoming_level G L x y ->
    mem x stack \/ M y = m \/ y \in without;
}.

Lemma invb_in_stack_node : forall G L M m root target x stack W,
  invb G L M m root target stack W ->
  mem x stack -> x \in nodes G.
Proof.
  introv HI HM. lets H: invb_stack_node HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_node.

Lemma invb_in_stack_marked : forall G L M m root target x stack W,
  invb G L M m root target stack W ->
  mem x stack -> M x = m.
Proof.
  introv HI HM. lets H: invb_stack HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_marked.

Lemma invb_without_weaken : forall G L M m root target stack without without',
  without \c without' ->
  invb G L M m root target stack without ->
  invb G L M m root target stack without'.
Proof.
  introv HW HI. constructor; try apply HI.
  intros x y ? ?. forwards~ Hedge: invb_marked_edges HI.
  rew_set in HW. specializes HW y. tauto.
Qed.

Lemma invb_stack_pop : forall G L M m root target x ys stack,
  to_set ys = incoming_level G L x ->
  invb G L M m root target (x :: stack) \{} ->
  invb G L M m root target stack (without true nil ys).
Proof.
  introv Hys HI. unfold without. lets HI': HI. destruct HI.
  rew_listx in *. unpack. constructor~.
  intros x' y ? ?. forwards~: invb_marked_edges0 x' y.
  rew_listx in *. repeat branches; try tauto.
  { subst x'. right. right. rew_set. rew_listx. splits~.
    rewrites mem_to_set. rewrite~ Hys. }
  { rew_set in *. false~. }
Qed.

Lemma invb_skip_marked : forall G L M m root target x ys' y ys stack,
  to_set ys = incoming_level G L x ->
  M y = m ->
  invb G L M m root target stack (without true ys' ys) ->
  invb G L M m root target stack (without true (ys' & y) ys).
Proof.
  introv Hys Hy HI. constructor; try apply HI.
  intros x' y' ? ?. forwards~: invb_marked_edges HI x' y'.
  repeat branches; try tauto.
  tests~: (y' = y); [].
  right. right. unfold without in *. rew_set in *. rew_listx in *.
  tauto.
Qed.

Lemma invb_mark : forall G L M m root target x ys' y ys stack,
  M x = m ->
  to_set ys = incoming_level G L x ->
  mem y ys ->
  y <> target ->
  invb G L M m root target stack (without true ys' ys) ->
  invb G L (fupdate M y m) m root target (y :: stack) (without true (ys' & y) ys).
Proof.
  introv Hx Hys Hy Hytarget HI.
  constructor; try fupdate_case; try apply HI.
  { rew_listx. splits~; try apply HI. }
  { rew_listx. splits; [ fupdate_case |].
    applys~ Forall_pred_incl (invb_stack HI). intros ? ?. fupdate_case. }
  { intros z Hz. fupdate_case_in Hz.
    { subst z.
      applys~ rtclosure_r x. now applys~ covariant_rtclosure HI.
      unfold incoming_src_marked, inter, src_marked. splits~. fupdate_case. }
    { applys~ covariant_rtclosure HI. } }
  { intros x' y' Hx' Hx'y'. rew_listx. fupdate_case_in Hx'.
    fupdate_case.
    forwards~: invb_marked_edges HI x' y'. repeat branches; try tauto.
    right. right. applys~ without_step. }
Qed.

Lemma invb_empty : forall G L M m root target,
  invb G L M m root target nil \{} ->
  forall x, reachable (incoming_level G L) root x -> M x = m.
Proof.
  introv HI.
  lets: ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
  - applys~ HI.
  - intros y z ? ? ?. lets Hedge: invb_marked_edges HI y z.
    rew_listx in Hedge. rew_set in Hedge. tauto.
Qed.

Lemma invb_init : forall G L M m root target,
  root \in nodes G ->
  target \in nodes G ->
  root <> target ->
  (forall x, M x = m <-> x = root) ->
  invb G L M m root target (root :: nil) \{}.
Proof.
  introv Hroot Htarget Hrt HM. constructors~.
  { rewrite~ HM. }
  { intro H. rewrite~ HM in H. }
  { rew_listx~. }
  { rew_listx. splits~. rewrite~ HM. }
  { intros x Hx. rewrite HM in Hx. subst x.
    apply rtclosure_refl. }
  { intros x y Hx Iy. rewrite HM in Hx. subst x. autos~. }
Qed.

Opaque without.

(******************************************************************************)

Lemma visit_backward_spec :
  forall (g: loc) G L M I E,
  forall (root target: node) (m: mark) (fuel: int) (stack: list node),
    0 <= fuel ->
    Inv G L I E ->
    invb G L M m root target stack \{} ->
    app visit_backward [g target m fuel stack]
      PRE (g ~> GraphImpl G L M I E)
      POST (fun (res: visit_backward_result_) =>
        Hexists M', g ~> GraphImpl G L M' I E \*
        \[ (forall x, M' x = m -> reachable (incoming_src_marked G L M' m) root x) /\
           M' target <> m /\
           match res with
           | VB_Found =>
             reachable (incoming_src_marked G L M' m) root target
           | VB_Complete =>
             forall x, reachable (incoming_level G L) root x -> M' x = m
           | VB_Timeout =>
             True
           end
        ]
      ).
Proof.
  introv. sets_eq measure: (fuel + length stack). gen M fuel stack.
  induction_wf IH: (downto (-1)) measure. hide IH.
  introv ? Hfuel HInv Hinvb.
  subst measure.
  xcf. xmatch_no_intros.
  { (* VB_Complete *)
    intros ->. xrets. splits~; try apply Hinvb. applys~ invb_empty. }

  intros x stack' ->.
  Transparent node. fold node in *. (*??*) Global Opaque node.
  xcleanpat. xapp~ as ys. intros [incoming_nodup Hincoming].
  rewrites~ (>> Inv_incoming) in Hincoming.
  xfun as ifoldf. hide Sifoldf. xlet as [[stack'' fuel'] continue].

  (* Loop invariant for ifold *)
  xapp ys (fun (ys': list node) '(stack'', fuel') (continue: bool) =>
    Hexists M', g ~> GraphImpl G L M' I E \*
    \[ invb G L M' m root target stack'' (without continue ys' ys) /\
       fuel' + length stack'' <= fuel + length stack' /\
       M' x = m /\
       if continue then (
         0 <= fuel'
       ) else (
         fuel' = -1 \/ (0 <= fuel' /\ mem target ys)
       ) ]
  ).
  exact (@nil node, 0). (* ? *)

  (* body of the loop *)
  { intros y ys' [stack'' fuel'] Hys.
    xpull. intros M' (Hinvb' & Hmeasure & Hx & Hfuel'). unfold ccai_normal. xapp.
    xmatch. xif.
    { assert (0 < fuel') by math. clear C.
      xrets. xapps. xif.
      { (* y = target *)
        subst y. xrets~. splits~. applys~ invb_without_weaken. }
      xapps~. xapps.
      xif.
      { (* M y = m *)
        xrets. splits~. applys~ invb_skip_marked. }
      { (* Mark y and add it to the stack *)
        xapps~. xrets. splits~.
        { applys~ invb_mark. }
        { rew_listx. math. }
        { fupdate_case. } } }
    { xrets. splits~. applys~ invb_without_weaken. } }

  (* entering the loop *)
  { splits~. applys~ invb_stack_pop. }

  (* the rest of the program *)
  xpull. intros ys' M' (Hinvb' & Hmeasure & Hx & Hacc) Hys'.
  xmatch. xif. xrets. xif.
  { (* VB_Timeout *)
    xrets. case_if~; []. splits~; apply Hinvb'. }
  { (* VB_Found *)
    xrets. case_if~; []. splits; try solve [apply Hinvb'].
    branches; [ false; math |]. unpack.
    applys rtclosure_r x. applys~ Hinvb'. unfolds~ incoming_src_marked, inter. }

  case_if~; []. subst ys'. rewrite~ without_everything in Hinvb'.
  (* Tail-recursive call *)
  xapp~. rew_list~.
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
             (forall x,
                 M' x = visited_mark ->
                 L x = L v /\ reachable (has_edge G) x v)
             /\
             ((L w < L v /\
               new_w_level = L v /\
               forall x,
                 (L x = L v /\ reachable (has_edge G) x v) ->
                 M' x = visited_mark)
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
      applys~ reachable_same_level. }
    { (* L w <> L v *)
      xclose~ g. xrets~. splits~.
      { intros. applys~ exploit_reachable_incoming_src_marked. }
      { left. splits~. intros; unpack. forwards~: reachable_same_level. } } }
Qed.

Hint Extern 1 (RegisterSpec backward_traversal) => Provide backward_traversal_spec.
