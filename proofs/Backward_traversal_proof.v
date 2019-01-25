Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

Require Import BigO.CFMLBigO.
Require Import ssreflect.
Require Import PolTac.PolTac.
Require Import elia.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation.

Require Import TLCBuffer LibRelationExtra LibTacticsExtra.
Require Import GraphModel RawGraph Paths.
Require Import GraphFunctionalInvariants GraphCostInvariants.
Require Import IFold_proof.
Require Traversal.

Open Scope set_scope.
Open Scope graph_scope.

Section Backward_traversal.

Context `{GM: GraphModel vertex}.

Implicit Types x y z : vertex.
Implicit Types G : graph vertex.
Implicit Types L : vertex -> int. (* levels *)
Implicit Types M : vertex -> mark. (* marks *)
Implicit Types Ms : set mark. (* valid marks *)
Implicit Types I : vertex -> set vertex. (* incoming vertices *)

Local Ltac auto_tilde ::= eauto with graph maths.
Local Ltac done ::= solve [autos~].

(******************************************************************************)

Definition visited M m : set vertex :=
  \set{ x | M x = m }.

Record invb
       G L M (m: mark) (source target: vertex)
       (visited_edge: set (vertex * vertex))
       (stack: list vertex) (processing: list (vertex * vertex))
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
  source \in vertices G ->
  target \in vertices G ->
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

Definition swap : vertex*vertex -> vertex*vertex :=
  fun '(x, y) => (y, x).

Lemma swap_inj : LibOperation.injective swap.
Proof. intros [u v] [u' v'] ?. simpl in *. congruence. Qed.

Definition edges_rev (S: set (vertex * vertex)) :=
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

Lemma visit_backward_spec_raw :
  sigT (fun a =>
  sigT (fun b =>
  sig (fun c =>
  0 <= a /\
  0 <= b /\
  (forall g G L M Ms I,
   forall (source target: vertex) (m: mark) (fuel: int) visited_edge (stack: list vertex),
   let cost := (fun '(x, y) => a * x + b * y + c) in
     m \in Ms ->
     0 <= fuel ->
     Inv G L I ->
     invb G L M m source target visited_edge stack nil ->
     app visit_backward [g target m fuel stack]
       PRE (\$ cost (fuel, fuel + length stack) \* IsRawGraph g G L M Ms I)
       POST (fun (res: visit_backward_result_) =>
         Hexists M', IsRawGraph g G L M' Ms I \*
         \[ (forall x, M' x = m -> reachable (incoming_level G L) source x) /\
            M' target <> m /\
            M' source = m /\
            match res with
            | VisitBackwardCyclic =>
              reachable (incoming_level G L) source target
            | VisitBackwardCompleted =>
              forall x, reachable (incoming_level G L) source x -> M' x = m
            | VisitBackwardInterrupted =>
              card visited_edge + fuel <= card (coacc_edges_at_level G L (L source) source)
            end
         ]
       )
  )))).
Proof.
  begin defer assuming step_cost stop_cost in _g.
  let t := type of step_cost in unify t int.
  let t := type of stop_cost in unify t int.
  begin defer assuming a b c in gcost.
  defer Ha: (0 <= a). defer Hb: (0 <= b).
  exists a b c. splits~.
  introv. sets_eq measure: (fuel + length stack). gen M visited_edge fuel stack.
  induction_wf IH: (downto (-1)) measure. hide IH.
  introv -> Hm Hfuel HInv Hinvb.
  xcf. weaken. xpay. xvals. xmatch_no_intros.
  { (* VisitBackwardCompleted *)
    intros ->. xrets. splits~; try apply Hinvb. applys~ invb_complete. }

  intros x stack' ->.
  xcleanpat.
  xapp~ as ys. intros [incoming_nodup Hincoming].
  rewrites~ (>> Inv_incoming) in Hincoming.
  xfun as ifoldf. hide Sifoldf.

  pose cred_inv fuel (interrupted: bool) :=
    (Z.max 0 fuel * step_cost + if interrupted then 0 else stop_cost).

  assert (Hcred_step: forall fuel interrupted, fuel > 0 ->
    cred_inv fuel interrupted = cred_inv (fuel - 1) interrupted + step_cost).
  { intros. unfold cred_inv. rewrite !Z.max_r //. by pols. }

  assert (Hcred_stop: forall fuel, fuel > 0 ->
    cred_inv fuel false = cred_inv fuel true + stop_cost).
  { intros. unfold cred_inv. rewrite !Z.max_r //. }

  assert (Hcred_nonneg: forall fuel interrupted,
    0 <= cred_inv fuel interrupted).
  { intros. unfold cred_inv.
    defer?: (0 <= step_cost) in _g. defer?: (0 <= stop_cost) in _g.
    case_if; math_nia. }

  (* Loop invariant for ifold *)
  pose invfuel := (fun (interrupted: bool) fuel =>
    if interrupted then (mem target ys /\ 0 <= fuel) \/ fuel = -1
    else 0 <= fuel
  ).

  xlet as [[stack'' fuel'] interrupted].
  xapp_spec (spec interruptible_fold_remaining_spec) (* FIXME *)
    (fun (ys': list vertex) '(stack'', fuel') (interrupted: bool) =>
      Hexists M' visited_edge' ys'', IsRawGraph g G L M' Ms I \*
      \$ cred_inv fuel' interrupted \*
      \[ invb G L M' m source target visited_edge' stack'' (mkedges x ys'') /\
         (if interrupted then True else ys'' = ys') /\
         fuel' <= fuel /\
         invfuel interrupted fuel' /\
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
    intros (Hinvb' & -> & ? & Hfuel' & Hmeasure & Hf & Hvis & Hx).

    weaken. xapp. xpay. xmatch. xrets~. xif_guard.
    { subst fuel'. xbreak~. subst invfuel. splits~. case_if~. case_if~. }
    { assert (0 < fuel') by math. clear C.
      xapps~. xif.
      { (* y = target *)
        subst y. xbreak~. subst invfuel. splits~. }
      xapps~. intros. xif.
      { (* M y = m *)
        xcontinue~.
        subst invfuel. rewrite mkedges_cons in Hinvb'.
        split. applys~ invb_skip_marked x. splits~.
        { apply~ finite_union. apply~ finite_single. }
        { case_if~. case_if~. rewrite <-Hvis.
          rewrite~ card_disjoint_union_single. } }
      { (* Mark y and add it to the stack *)
        xapps~. xcontinue~.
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
        rewrite !(Z.max_l 0) //. ring_simplify. defer in _g. }
      { repeat case_max; pols.
        - rewrite Hcred_step // -Hcred_nonneg. pols. defer in _g.
        - rewrite (Hcred_step fuel') //. pols. defer in _g.
        - rewrite (Hcred_step fuel') //. pols. defer in _g.
        - rewrite (Hcred_stop fuel') //. pols. defer in _g. } } }

  (* entering the loop *)
  { split. now applys~ invb_stack_pop. splits~. apply~ Hinvb. case_if~. }

  (* the rest of the program *)
  subst invfuel. xpull. intros ys' M' visited_edge' ys''.
  intros (Hinvb' & Hys'' & Hfuel'le & Hfuel' & Hmeasure & Hf & Hvis & Hx) Hys'.
  xmatch. xif. xrets. xif.
  { (* VisitBackwardInterrupted *)
    xrets. apply Hcred_nonneg.
    case_if~;[]. splits~; try now apply Hinvb'.
    rewrite <-Hvis. rewrites~ <-(>> edges_rev_card visited_edge').
    rewrite <-to_nat_le_nat_le, !to_nat_nat by math.
    applys~ card_le_of_incl. applys~ invb_visited_edge_at_level.
  }
  { (* VisitBackwardCyclic *)
    xrets. apply Hcred_nonneg.
    case_if~;[].
    splits; try solve [apply Hinvb']. applys~ invb_target_notmarked.
    branches Hfuel'; [| false; math ]; unpack.
    applys~ rtclosure_r x. applys~ Hinvb'. }

  case_if~; [now false~|]. subst ys'.
  (* Tail-recursive call *)
  (* weaken. FIXME *) xapp~. now rew_list~.
  { piggybank: *. rewrite <-Z.le_sub_le_add_l.
    unfold cred_inv. rewrite (Z.max_r _ fuel') //.
    transitivity ((a - step_cost) * fuel' + b * (fuel' + length stack'') + c - stop_cost). math_nia.
    defer?: (0 <= a - step_cost).
    transitivity ((a - step_cost) * fuel + b * (fuel + length stack') + c - stop_cost). math_nia.
    assert (length stack' = length (x :: stack') - 1) as -> by rew_list~. rewrite Z.add_sub_assoc.
    piggybank: * done. }

  intros res. hpull; intros M'' (? & ? & ? & ?). hsimpl.
  splits~. now destruct~ res.

  simpl.
  assert (Hfs: 0 <= fuel + length stack) by rew_list~.
  generalize fuel (fuel + length stack) Hfuel Hfs.
  intros x y Hx Hy. clears Hfuel Hfs.
  { rewrite (Z.max_r 0 0) // Z.add_0_l (Z.max_r 0 x) //. rewrite Z.max_r. math_lia.
    repeat case_max; pols.
    - deferred; intros. defer: (1 <= c). math_nia.
    - rewrite <-Hy. pols.
      transitivity (step_cost * x + c). pols. defer. pols. deferred; math_nia.
    - apply (Zplus_le_reg_r _ _ b). pols. defer.
    - deferred. math_nia. }

  end defer. elia. end defer. elia.
Qed.

Definition visit_backward_cost_a := projT1 visit_backward_spec_raw.
Definition visit_backward_cost_b := projT1 (projT2 visit_backward_spec_raw).
Definition visit_backward_cost_c := proj1_sig (projT2 (projT2 visit_backward_spec_raw)).
Definition visit_backward_cost_a_nonneg : 0 <= visit_backward_cost_a :=
  proj1 (proj2_sig (projT2 (projT2 visit_backward_spec_raw))).
Definition visit_backward_cost_b_nonneg : 0 <= visit_backward_cost_b :=
  proj1 (proj2 (proj2_sig (projT2 (projT2 visit_backward_spec_raw)))).
Definition visit_backward_spec :=
  proj2 (proj2 (proj2_sig (projT2 (projT2 visit_backward_spec_raw)))).

Hint Extern 1 (RegisterSpec visit_backward) =>
  Provide visit_backward_spec.

Arguments Filter.sort : simpl never.

Lemma backward_traversal_spec_raw :
  sigT (fun a =>
  sig (fun b =>
  0 <= a /\
  (forall fuel g G L M Ms I (v w: vertex),
   let cost := (fun n => a * n + b) in
   0 <= fuel ->
   v <> w ->
   v \in vertices G ->
   w \in vertices G ->
   L w <= L v ->
   Inv G L I ->
   app backward_traversal [fuel g v w]
     PRE (\$ cost fuel \* IsRawGraph g G L M Ms I)
     POST (fun (res: backward_traversal_result_) =>
       Hexists M' Ms',
         IsRawGraph g G L M' Ms' I \*
         \[ Inv G L I /\
            match res with
            | BackwardCyclic => reachable (has_edge G) w v
            | BackwardAcyclic => L v = L w /\ ~ reachable (has_edge G) w v
            | BackwardForward new_w_level visited_mark =>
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
                   fuel <= card (coacc_edges_at_level G L (L v) v)))
            end
         ]
     )))).
Proof.
  begin defer assuming a b. exists a b.
  defer Ha: (0 <= a). splits~.
  introv Hfuel Hvw Hv Hw Hlevels HInv. xcf.
  weaken. xpay. xapp as freshmark. intros Hfreshmark.
  xapps~. xapps~.
  { rew_set. auto. }
  xapp~ as visit_res.
  { rew_set. auto. }
  { apply~ invb_init. intro x. fupdate_case. tauto. iff HH; now false~. }

  intros M' (Hmarked & Hw_nomark & Hv_mark & Hres). xmatch.
  { (* visit_res = VisitBackwardCyclic *)
    xrets. splits~;[].
    apply use_path_reverse. eapply covariant_rtclosure; [| apply Hres].
    rel_crush. }
  { (* visit_res = VisitBackwardInterrupted *)
    xcleanpat. xrets. splits~.
    intros. applys~ exploit_reachable_incoming_level. }
  { (* visit_res = VisitBackwardCompleted *)
    xcleanpat. xapps~. xrets. xif.
    { (* L w = L v *)
      xrets. splits~.
      intro Hpath. forwards~: prove_path_reverse Hpath. forwards~: Hres w.
      applys~ Inv_reachable_same_level. }
    { (* L w <> L v *)
      xrets. splits~.
      { intros. applys~ exploit_reachable_incoming_level. }
      { left. splits~. intros. forwards~: Inv_reachable_same_level. } } }

  set Lv := L v. rew_list.
  rewrite -/visit_backward_cost_c -/visit_backward_cost_b -/visit_backward_cost_a.
  rewrite (Z.max_l 0 0) // ?Z.add_0_l ?Z.add_0_r. apply Z.eq_le_incl.
  (* TODO: polf + argument? *)
  defer ->: (a = visit_backward_cost_a + visit_backward_cost_b). pols. defer.
  end defer. do 2 eexists; splits~.
  now rewrite -visit_backward_cost_a_nonneg -visit_backward_cost_b_nonneg.
Qed.

Definition backward_traversal_cost_a :=
  projT1 backward_traversal_spec_raw.
Definition backward_traversal_cost_b :=
  proj1_sig (projT2 backward_traversal_spec_raw).
Definition backward_traversal_cost_a_nonneg : 0 <= backward_traversal_cost_a :=
  proj1 (proj2_sig (projT2 backward_traversal_spec_raw)).
Definition backward_traversal_spec :=
  proj2 (proj2_sig (projT2 backward_traversal_spec_raw)).

End Backward_traversal.

Hint Extern 1 (RegisterSpec backward_traversal) =>
  Provide backward_traversal_spec.

Hint Resolve backward_traversal_cost_a_nonneg.
