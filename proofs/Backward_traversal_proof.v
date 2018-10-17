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
Require Import GraphModel GraphImpl GraphInv Graph Paths.
Require Import IFold_proof.

Require Import BigO.CFMLBigO.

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

  Hypothesis cred_pre_split : forall A (F:~~A) H Q c1 c2,
    F (\$ c1 \* \$ c2 \* H) Q ->
    F (\$ (c1 + c2) \* H) Q.



Ltac hsimpl_inst_credits_cost_setup tt ::=
  match goal with
  | |- _ ==> ?Q =>
    match Q with context [ \$ _ ] => fail 1 end
  end;
  match goal with
  | |- \$ ?cost ==> _ => is_evar cost; apply hsimpl_start_1
  | |- \$ ?cost \* _ ==> _ => is_evar cost
  (* | |- \$ (?cost _) ==> _ => is_evar cost; apply hsimpl_start_1 *)
  (* | |- \$ (?cost _) \* _ ==> _ => is_evar cost *)
  (* these cases should not be necessary, because of refine_credits_preprocess? *)
  end;
  match goal with
  | |- _ ==> _ \* \$ _ => apply hsimpl_starify
  | |- _ ==> \$ _ \* _ => apply hsimpl_starify_left
  | |- _ ==> _ \* \$ _ \* _ => idtac
  (* FIXME? *)
  | |- _ ==> (_ \* \$ _) \* _ => apply hsimpl_assoc_right_1
  | |- _ ==> (\$ _ \* _) \* _ => apply hsimpl_assoc_right_2
  | |- _ ==> (_ \* \$ _ \* _) \* _ => apply hsimpl_assoc_right_3
  (* *)
  | |- _ ==> _ \* _ => apply intro_zero_credits_right
  end.

From Coq Require Import ssreflect.

Ltac done ::= solve [autos~].

Require Import BigO.BigEnough.

Ltac case_max :=
  match goal with |- context [Z.max ?n ?m] =>
    destruct (Z.max_spec_le n m) as [(? & ->) | (? & ->)]
  end.

Require Import BigO.Filter.

(* XXX close *)
Ltac big_close i :=
  instantiate (1 := 0) in (Value of i);
  exists i; reflexivity.

Lemma visit_backward_spec :
  specZ [cost \in_O id] (
    forall g G L M I,
    forall (source target: node) (m: mark) (fuel: int) visited_edge (stack: list node),
      0 <= fuel ->
      Inv G L I ->
      invb G L M m source target visited_edge stack nil ->
      app visit_backward [g target m fuel stack]
        PRE (\$ cost fuel \* g ~> GraphImpl G L M I)
        POST (fun (res: visit_backward_result_) =>
          Hexists M', g ~> GraphImpl G L M' I \*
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
        )
  ).
Proof.
  begin defer assuming step_cost stop_cost in _g.
  let t := type of step_cost in unify t int.
  let t := type of stop_cost in unify t int.
  xspecO_refine recursive. intros cost Mcost Dcost ?.
  introv. sets_eq measure: (fuel + length stack). gen M visited_edge fuel stack.
  induction_wf IH: (downto (-1)) measure. hide IH.
  introv -> Hfuel HInv Hinvb.
  xcf. weaken. xpay. xmatch_no_intros.
  { (* VB_Complete *)
    intros ->. xrets. splits~; try apply Hinvb. applys~ invb_complete. }

  intros x stack' ->.
  xcleanpat. xapp~ as ys. intros [incoming_nodup Hincoming].
  rewrites~ (>> Inv_incoming) in Hincoming.
  xfun as ifoldf. hide Sifoldf.

  (* pose_big step_cost int. *)
  (* pose_big stop_cost int. *)
  pose cred_inv fuel continue :=
    (Z.max 0 fuel * (CFMLBigO.cost ifold_remaining_spec tt + step_cost)
     + if continue then stop_cost else 0).

  (* Loop invariant for ifold *)
  sets invfuel : (fun (continue: bool) fuel =>
    if continue then 0 <= fuel
    else (mem target ys /\ 0 <= fuel) \/ fuel = -1
  ).

  xlet as [[stack'' fuel'] continue].

  eapply cred_pre_split.
  xapp_spec~ (spec ifold_remaining_spec) (* FIXME *)
    (fun (ys': list node) '(stack'', fuel') (continue: bool) =>
      Hexists M' visited_edge' ys'', g ~> GraphImpl G L M' I \*
      \$ cred_inv fuel' continue \*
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
    unfold ccai_normal.

    weaken. xapp. xpay. xmatch. xrets~. xif_guard.
    { subst fuel'. eapply cred_pre_split.
      xbreak~. subst invfuel. splits~. case_if~. case_if~. }
    { assert (0 < fuel') by math. clear C.
      xapps~. xif.
      { (* y = target *)
        subst y. eapply cred_pre_split. xbreak~. subst invfuel. splits~. }
      xapps~. xapps~. xif.
      { (* M y = m *)
        eapply cred_pre_split. eapply cred_pre_split. xcontinue~.
        subst invfuel. rewrite mkedges_cons in Hinvb'.
        split. applys~ invb_skip_marked x. splits~.
        { apply~ finite_union. apply~ finite_single. }
        { case_if~. case_if~. rewrite <-Hvis.
          rewrite~ card_disjoint_union_single. } }
      { (* Mark y and add it to the stack *)
        xapps~.
        eapply cred_pre_split. eapply cred_pre_split. xcontinue~.
        rewrite mkedges_cons in Hinvb'.
        subst invfuel. split. applys~ invb_mark. splits~.
        { rew_listx. math. }
        { apply~ finite_union. apply~ finite_single. }
        { case_if~. case_if~. rewrite <-Hvis.
          rewrite~ card_disjoint_union_single. }
        { fupdate_case. } } }

    { case_if.
      { subst fuel'.
        unfold cred_inv.
        rewrite !(Z.max_l 0) //. ring_simplify.
        rewrite ?Z.mul_0_l ?Z.add_0_r ?Z.add_0_l.
        rewrite Z.max_l. by apply cost_nonneg. defer in _g. }
      { set c1 := CFMLBigO.cost node_eq_spec tt.
        set c2 := CFMLBigO.cost break_with_spec tt.
        set c3 := CFMLBigO.cost continue_with_spec tt.
        set c4 := CFMLBigO.cost ifold_remaining_spec tt.
        set c5 := CFMLBigO.cost get_mark_spec tt.
        set c6 := CFMLBigO.cost set_mark_spec tt.
        set c7 := CFMLBigO.cost mark_eq_spec tt.
        case_max. rewrite Z.add_0_r. admit.
        rewrite ?Z.add_0_l ?Z.add_0_r.
        assert (cred_inv fuel' true = cred_inv (fuel' - 1) true + step_cost + c4) as Hcredinv_step.
        { unfold cred_inv. rewrite !(Z.max_r 0) //. rewrite Z.mul_sub_distr_r Z.mul_1_l. math. }
        rewrite Hcredinv_step.
        case_max. case_max.
        { enough (1 + c1 + c5 + c7 + c6 + c3 <= step_cost) by math. defer in _g. }
        { enough (1 + c1 + c5 + c7 + c3 <= step_cost) by math. defer in _g. }
        assert (cred_inv fuel' false = cred_inv fuel' true - stop_cost) as ->.
        { unfold cred_inv. rewrite !(Z.max_r 0) //. }
        rewrite Hcredinv_step.
        enough (1 + c1 + c2 <= stop_cost) by math. defer in _g.
  } } }

  (* entering the loop *)
  { split. now applys~ invb_stack_pop. splits~. apply~ Hinvb. case_if~. }

  (* the rest of the program *)
  xpull. intros ys' M' visited_edge' ys''.
  intros (Hinvb' & Hys'' & Hfuel' & Hmeasure & Hf & Hvis & Hx) Hys'.
  set cred_inv_rest := \$ cred_inv _ _.
  xmatch. xif. xrets. xif.
  { (* VB_Timeout *)
    xrets. admit. (* TODO *) case_if~;[]. case_if~;[]. splits~; try now apply Hinvb'.
    rewrite <-Hvis.
    rewrites~ <-(>> edges_rev_card visited_edge').
    rewrite <-to_nat_le_nat_le, !to_nat_nat by math.
    applys~ card_le_of_incl. applys~ invb_visited_edge_at_level.
  }
  { (* VB_Found *)
    xrets. admit. (* TODO *) case_if~;[]. case_if~;[]. unfold invfuel in Hfuel'.
    splits; try solve [apply Hinvb']. applys~ invb_target_notmarked.
    branches; [| false; math ]; unpack.
    applys~ rtclosure_r x. applys~ Hinvb'. }

  case_if~; []. subst ys'.
  (* Tail-recursive call *)
  unfold invfuel in *.
  xapp~. now rew_list~.
  { unfold cred_inv_rest.
    enough (cred_inv fuel' true <= cost fuel') by admit.
    unfold cred_inv. rewrite Z.max_r //. generalize fuel' Hfuel'. defer. }
  intros res. hpull; intros M'' (? & ? & ? & ?). hsimpl~. splits~.
  destruct~ res. case_if~.

  { rewrite (Z.max_l 0 0) // (Z.max_r 0 fuel) // Z.add_0_r.
    generalize fuel Hfuel. defer. }
  close cost.

  begin defer assuming a b.
  (* pose_big a int. pose_big b int. *)
  exists (fun (x:Z_filterType) => a * x + b).
  repeat split.
  { intros.
    defer: (cost ifold_remaining_spec tt + step_cost <= a).
    defer: (stop_cost <= b).
    (* assert (cost ifold_remaining_spec tt + step_cost <= a) by big. *)
    (* assert (stop_cost <= b) by big. *)
    math_nia. }
  { intros.
    case_max. case_max.
    defer?: (0 <= a).
    (* assert (0 <= a) by big. *)
    enough (1 <= b) by math_nia. defer. (* big. *)
    deferred ?: (cost ifold_remaining_spec tt + step_cost <= a).
    defer ?: (1 + cost incoming_spec tt + cost ifold_remaining_spec tt + stop_cost <= b).
    (* assert (1 + cost incoming_spec tt + cost ifold_remaining_spec tt + stop_cost <= b) by big. *)
    math_nia.
    deferred; intros. math_nia. }

  cleanup_cost. deferred: (0 <= a). Monotonic.monotonic. Dominated.dominated.
  end defer. exists_big a int. exists_big b int. repeat split; big. big_close b. big_close a.

  end defer.
  exists_big step_cost int. exists_big stop_cost int. repeat split; big.
  big_close stop_cost. big_close step_cost.
Qed.

Hint Extern 1 (RegisterSpec visit_backward) => Provide visit_backward_spec.

Lemma backward_traversal_spec :
  forall g G L M (v w: node),
  v <> w ->
  v \in nodes G ->
  w \in nodes G ->
  L w <= L v ->
  app backward_traversal [g v w]
    PRE (g ~> Graph G L M)
    POST (fun (res: backward_traversal_result_) =>
      Hexists M',
        g ~> Graph G L M' \*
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
