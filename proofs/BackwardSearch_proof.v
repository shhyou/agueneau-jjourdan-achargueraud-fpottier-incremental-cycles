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

Section BackwardSearch.

Context `{GM: GraphModel vertex}.

Implicit Types x y z : vertex.
Implicit Types G : graph vertex.
Implicit Types L : vertex -> int. (* levels *)
Implicit Types M : vertex -> mark. (* marks *)
Implicit Types Ms : set mark. (* valid marks *)
Implicit Types I : vertex -> set vertex. (* incoming vertices *)
Implicit Types P : vertex -> option vertex.

Local Ltac auto_tilde ::= eauto with graph maths.
Local Ltac done ::= solve [autos~].

(******************************************************************************)

Definition visited M m : set vertex :=
  \set{ x | M x = m }.

Definition rel_pfun (A: Type) (f: A -> option A): binary A :=
  fun (x y: A) => f x = Some y.

Record invb
       G L M P (m: mark) (source target: vertex)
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

  invb_parent: forall x,
    M x = m -> reachable (rel_pfun P) x source;

  invb_parent_visited: forall x y,
    M x = m -> P x = Some y -> M y = m;
}.

Hint Resolve invb_visited_edge_finite.

(******************************************************************************)
(* Hints *)

Hint Resolve invb_trav.

Lemma visited_prove : forall M m x,
  x \in visited M m ->
  M x = m.
Proof. introv H. unfold visited in H. set_prove. Qed.

Hint Resolve visited_prove.

Lemma invb_target_notmarked : forall G L M P m source target visited_edge stack processing,
  invb G L M P m source target visited_edge stack processing ->
  M target <> m.
Proof.
  introv HI. forwards~ HT: Traversal.Inv_target HI.
  rew_set in HT. applys~ HT. set_prove.
Qed.

Hint Resolve invb_target_notmarked.

(******************************************************************************)

Lemma invb_stack_pop : forall G L M P m source target visited_edge x ys stack,
  to_set ys = incoming_level G L x ->
  noduplicates ys ->
  invb G L M P m source target visited_edge (x :: stack) nil ->
  invb G L M P m source target visited_edge stack (mkedges x ys).
Proof.
  introv Hys NDys HI. constructor; [| apply HI ..]. apply~ Traversal.Inv_stack_pop.
Qed.

Lemma invb_skip_marked : forall G L M P m source target visited_edge x y ys stack,
  M y = m ->
  invb G L M P m source target visited_edge stack ((x, y) :: ys) ->
  invb G L M P m source target (visited_edge \u \{(x, y)}) stack ys.
Proof.
  introv Hy HI.
  constructor; try apply HI.
  { apply~ Traversal.Inv_visit_edge_stop_visited. }
  { apply finite_union; [ apply HI | apply finite_single ]. }
Qed.

Lemma invb_mark : forall G L M P m source target visited_edge x y ys stack,
  incoming_level G L x y ->
  M y <> m ->
  y <> target ->
  invb G L M P m source target visited_edge stack ((x, y) :: ys) ->
  invb G L (fupdate M y m) (fupdate P y (Some x)) m source target (visited_edge \u \{(x, y)}) (y :: stack) ys.
Proof.
  introv Hedge Hy Hytarget HI.
  constructor.
  { equates 4. applys~ Traversal.Inv_visit_edge_continue (visited M m).
    unfold visited. rew_set. intro z. rew_set. fupdate_case; subst; tauto. }
  { apply finite_union; [ apply HI | apply finite_single ]. }
  { intros z Hz.
    lets Hparent: invb_parent_visited HI.
    assert (HH: forall x z zzz, reachable (rel_pfun P) x z -> M x = m ->
                                reachable (rel_pfun (fupdate P y (Some zzz))) x z).
    { pose ltac_mark; induction 1 using rtclosure_ind_l; gen_until_mark.
      { intros. apply rtclosure_refl. }
      { intros zzz u v w Hvu Huw Huw' HMv. unfold rel_pfun in Hvu.
        forwards~ HMu: Hparent Hvu. specializes~ Huw'. unpack.
        apply rtclosure_l with u; auto. unfold rel_pfun. fupdate_case. } }
    fupdate_case_in Hz; subst.
    { apply rtclosure_l with x. now unfold rel_pfun; fupdate_case.
      apply~ HH. apply~ HI. }
    { apply~ HH. apply~ HI. } }
  { intros u v HMu Huv. fupdate_case_in Huv.
    { subst u. inversion Huv; subst v. fupdate_case. }
    { fupdate_case_in HMu. fupdate_case. forwards~: invb_parent_visited HI Huv. } }
Qed.

Lemma invb_init : forall G L M P m source target,
  source \in vertices G ->
  target \in vertices G ->
  source <> target ->
  (forall x, M x = m <-> x = source) ->
  P source = Some source ->
  invb G L M P m source target \{} (source :: nil) nil.
Proof.
  introv Hsource Htarget Hrt HM HP. constructors.
  { equates 4. applys~ Traversal.Inv_init.
    { intros. splits~. }
    { unfold visited. rew_set. tauto. } }
  { apply finite_empty. }
  { intros x Hx. rewrite~ (proj1 (HM x)). apply rtclosure_refl. }
  { intros x y Hx Hxy. rewrite (proj1 (HM x)) in Hxy; auto.
    rewrite HP in Hxy. injection Hxy;=> <-. firstorder. }
Qed.

Lemma invb_complete : forall G L M P m source target visited_edge,
  invb G L M P m source target visited_edge nil nil ->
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

Lemma invb_visited_edge_at_level : forall G L M P m source target visited_edge stack processing,
  invb G L M P m source target visited_edge stack processing ->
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

Lemma invb_set_parent : forall G L M P m source target visited_edge stack processing x,
  invb G L M P m source target visited_edge stack processing ->
  M target <> m ->
  M x = m ->
  incoming_level G L x target ->
  invb G L M (fupdate P target (Some x)) m source target visited_edge stack processing.
Proof.
  introv HI; intros*. constructor; try apply HI.
  { intros z Hz.
    lets Hparent: invb_parent_visited HI.
    assert (HH: forall x z zzz, reachable (rel_pfun P) x z -> M x = m ->
                                reachable (rel_pfun (fupdate P target (Some zzz))) x z).
    { pose ltac_mark; induction 1 using rtclosure_ind_l; gen_until_mark.
      { intros. apply rtclosure_refl. }
      { intros zzz u v w Hvu Huw Huw' HMv. unfold rel_pfun in Hvu.
        forwards~ HMu: Hparent Hvu. specializes~ Huw'. unpack.
        apply rtclosure_l with u; auto. unfold rel_pfun. fupdate_case. } }
    apply~ HH. apply~ HI. }
  { introv ? HP. fupdate_case_in HP. forwards~: invb_parent_visited HP. }
Qed.

(******************************************************************************)

Lemma visit_backward_spec_raw :
  sigT (fun a =>
  sigT (fun b =>
  sig (fun c =>
  0 <= a /\
  0 <= b /\
  (forall g G L M Ms I P,
   forall (source target: vertex) (m: mark) (fuel: int) visited_edge (stack: list vertex),
   let cost := (fun '(x, y) => a * x + b * y + c) in
     m \in Ms ->
     target \in vertices G -> (* FIXME? *)
     0 <= fuel ->
     Inv G L I ->
     invb G L M P m source target visited_edge stack nil ->
     app visit_backward [g target m fuel stack]
       PRE (\$ cost (fuel, fuel + length stack) \* IsRawGraph g G L M Ms I P)
       POST (fun (res: visit_backward_result_) =>
         Hexists M' P', IsRawGraph g G L M' Ms I P' \*
         \[ (forall x, M' x = m -> reachable (incoming_level G L) source x) /\
            (forall x, M' x = m -> reachable (rel_pfun P') x source) /\
            M' target <> m /\
            M' source = m /\
            match res with
            | VisitBackwardCyclic =>
              reachable (incoming_level G L) source target /\
              reachable (rel_pfun P') target source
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
  introv. sets_eq measure: (fuel + length stack). gen M P visited_edge fuel stack.
  induction_wf IH: (downto (-1)) measure. hide IH.
  introv -> Hm Htarget Hfuel HInv Hinvb.
  xcf. weaken. xpay. xvals. xmatch_no_intros.
  { (* VisitBackwardCompleted *)
    intros ->. xrets. splits~; try apply Hinvb. applys~ invb_complete. }

  intros x stack' ->.
  xcleanpat.
  xapp~ as ys. intros [incoming_nodup Hincoming].
  rewrites~ (>> Inv_incoming) in Hincoming.
  xfun as ifoldf. hide Sifoldf.

  pose cred_inv fuel := (fuel * step_cost + stop_cost).

  assert (Hcred_step: forall fuel, 0 < fuel ->
    cred_inv fuel = cred_inv (fuel - 1) + step_cost).
  { intros. unfold cred_inv. by pols. }

  assert (Hcred_nonneg: forall fuel, 0 <= fuel -> 0 <= cred_inv fuel).
  { intros. unfold cred_inv. defer?: (0 <= step_cost) in _g.
    defer?: (0 <= stop_cost) in _g. math_nia. }

  (* Loop invariant for ifold *)
  xlet as ifold_res.
  xapp_spec (spec interruptible_fold_remaining_spec) (* FIXME *)
    (fun (ys': list vertex) last_step =>
      Hexists M' P' visited_edge', IsRawGraph g G L M' Ms I P' \*
      match last_step with
      | Break timeout => \[ exists processing stack'',
        invb G L M' P' m source target visited_edge' stack'' processing /\
        if (timeout: bool) then
          nat_to_Z(card visited_edge') = card visited_edge + fuel
        else
          M' x = m /\ mem target ys ]
      | Continue (stack'', fuel') =>
        \$ cred_inv fuel' \* \[
        invb G L M' P' m source target visited_edge' stack'' (mkedges x ys') /\
        0 <= fuel' <= fuel /\
        fuel' + length stack'' <= fuel + length stack' /\
        card visited_edge' + fuel' = card visited_edge + fuel ]
      end
    ).

  (* body of the loop *)
  { intros y ys' [stack'' fuel'] Hys.
    xpull. intros M' P' visited_edge'.
    intros (Hinvb' & Hfuel'le & Hfuel' & Hmeasure).

    weaken. xapp. xpay. xmatch. xrets~. xif_guard.
    { subst fuel'. xbreak~. }
    { assert (0 < fuel') by math. clear C.
      xapps~. intros. xif.
      { (* M y = m *)
        xcontinue~.
        rewrite mkedges_cons in Hinvb'.
        split. applys~ invb_skip_marked x. splits~;[].
        rewrite <-Hmeasure. rewrite~ card_disjoint_union_single. }
      xapps~. xif.
      { (* y = target *)
        subst y. xbreak~. do 2 eexists. splits~. }
      { (* Mark y and add it to the stack *)
        xapps~. xapps~. xcontinue~.
        rewrite mkedges_cons in Hinvb'.
        split. applys~ invb_mark. splits~.
        { rew_listx. math. }
        { rewrite <-Hmeasure. rewrite~ card_disjoint_union_single. } } }

    { case_if.
      { subst fuel'. rewrite Z.max_l; pols.
        now rewrite -cost_nonneg //. rewrite /cred_inv. pols. defer in _g. }
      { repeat case_max; pols.
        - rewrite Hcred_step // -Hcred_nonneg //. pols. defer in _g.
        - rewrite (Hcred_step fuel') //. pols. defer in _g.
        - rewrite /cred_inv -(_: 0 <= step_cost) //. 2: by deferred in _g.
          pols. defer in _g.
        - rewrite (Hcred_step fuel') //. pols. defer in _g. } } }

  (* entering the loop *)
  { split. now applys~ invb_stack_pop. splits~. }

  (* the rest of the program *)
  xpull. intros ys' M' P' visited_edge' Hres.
  xmatch_no_intros. intros timeout ->.
  xpull. intros [p [stack'' (Hinvb' & Hfuel')]]. xif.
  { (* VisitBackwardInterrupted *)
    xrets. splits~; try now apply Hinvb'.
    rewrite <-Hfuel'. rewrites~ <-(>> edges_rev_card visited_edge').
    rewrite <-to_nat_le_nat_le, !to_nat_nat by math.
    applys~ card_le_of_incl. applys~ invb_visited_edge_at_level.
  }
  { (* VisitBackwardCyclic *)
    xapps~. xrets. unpack.
    forwards~ Hinvb'': invb_set_parent Hinvb'. (* FIXME *)
    splits; try solve [apply Hinvb''].
    now applys~ invb_target_notmarked.
    now applys~ rtclosure_r x; applys~ Hinvb''.
  applys~ rtclosure_l x; [| applys~ Hinvb'']. unfolds. now fupdate_case. }

  intros stack'' fuel' ->. subst ys'.
  xpull. intros (Hinvb' & Hfuel'le & Hfuel' & Hmeasure).
  (* Tail-recursive call *)
  (* weaken. FIXME *) xapp~. now rew_list~.
  { piggybank: *. rewrite <-Z.le_sub_le_add_l.
    unfold cred_inv.
    transitivity ((a - step_cost) * fuel' + b * (fuel' + length stack'') + c - stop_cost). math_nia.
    defer?: (0 <= a - step_cost).
    transitivity ((a - step_cost) * fuel + b * (fuel + length stack') + c - stop_cost). math_nia.
    assert (length stack' = length (x :: stack') - 1) as -> by rew_list~. rewrite Z.add_sub_assoc.
    piggybank: * done. }

  intros res. hpull; intros M'' P'' (? & ? & ? & ? & ?). hsimpl.
  splits~. now destruct~ res.

  simpl.
  assert (Hfs: 0 <= fuel + length stack) by rew_list~.
  generalize fuel (fuel + length stack) Hfuel Hfs.
  intros x y Hx Hy. clears Hfuel Hfs.
  { rewrite Z.add_0_r Z.max_r. math_lia.
    repeat case_max; try pols.
    - deferred; intros. defer: (1 <= c). math_nia.
    - rewrite <-Hy. pols.
      transitivity (step_cost * x + c). pols. defer. pols. deferred; math_nia.
    - apply (Zplus_le_reg_r _ _ b). pols. defer.
    - cancel_factors x; try solve [auto|deferred;math|defer]. rewrite <-Hy. pols.
      defer.
    - deferred; math_nia. }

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

Lemma backward_search_spec_raw :
  sigT (fun a =>
  sig (fun b =>
  0 <= a /\
  (forall fuel g G L M Ms I P (v w: vertex),
   let cost := (fun n => a * n + b) in
   0 <= fuel ->
   v <> w ->
   v \in vertices G ->
   w \in vertices G ->
   L w <= L v ->
   Inv G L I ->
   app backward_search [fuel g v w]
     PRE (\$ cost fuel \* IsRawGraph g G L M Ms I P)
     POST (fun (res: backward_search_result_) =>
       Hexists M' Ms' P',
         IsRawGraph g G L M' Ms' I P' \*
         \[ Inv G L I /\
            match res with
            | BackwardCyclic =>
              reachable (has_edge G) w v /\ reachable (rel_pfun P') w v
            | BackwardAcyclic => L v = L w /\ ~ reachable (has_edge G) w v
            | BackwardForward new_w_level visited_mark =>
              M' v = visited_mark
              /\ M' w <> visited_mark
              /\ (forall x,
                     M' x = visited_mark ->
                     L x = L v /\ reachable (has_edge G) x v /\ reachable (rel_pfun P') x v)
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
  xapps~. xapps~. xapps~.
  { rew_set. auto. }
  xapp~ as visit_res.
  { rew_set. auto. }
  { apply~ invb_init. intro x. fupdate_case. tauto. iff HH; now false~. fupdate_case. }

  intros M' P' (Hmarked & Hpar & Hw_nomark & Hv_mark & Hres). xmatch.
  { (* visit_res = VisitBackwardCyclic *)
    xrets. unpack. splits~;[].
    apply use_path_reverse. applys~ covariant_rtclosure. rel_crush. }
  { (* visit_res = VisitBackwardInterrupted *)
    xcleanpat. xrets. splits~.
    intros. splits~; applys~ exploit_reachable_incoming_level. }
  { (* visit_res = VisitBackwardCompleted *)
    xcleanpat. xapps~. xrets. xif.
    { (* L w = L v *)
      xrets. splits~.
      intro Hpath. forwards~: prove_path_reverse Hpath. forwards~: Hres w.
      applys~ Inv_reachable_same_level. }
    { (* L w <> L v *)
      xrets. splits~.
      { intros. splits~; applys~ exploit_reachable_incoming_level. }
      { left. splits~. intros. forwards~: Inv_reachable_same_level. } } }

  set Lv := L v. rew_list.
  rewrite -/visit_backward_cost_c -/visit_backward_cost_b -/visit_backward_cost_a.
  rewrite (Z.max_l 0 0) // ?Z.add_0_l ?Z.add_0_r. apply Z.eq_le_incl.
  (* TODO: polf + argument? *)
  defer ->: (a = visit_backward_cost_a + visit_backward_cost_b). pols. defer.
  end defer. do 2 eexists; splits~.
  now rewrite -visit_backward_cost_a_nonneg -visit_backward_cost_b_nonneg.
Qed.

Definition backward_search_cost_a :=
  projT1 backward_search_spec_raw.
Definition backward_search_cost_b :=
  proj1_sig (projT2 backward_search_spec_raw).
Definition backward_search_cost_a_nonneg : 0 <= backward_search_cost_a :=
  proj1 (proj2_sig (projT2 backward_search_spec_raw)).
Definition backward_search_spec :=
  proj2 (proj2_sig (projT2 backward_search_spec_raw)).

End BackwardSearch.

Hint Extern 1 (RegisterSpec backward_search) =>
  Provide backward_search_spec.

Hint Resolve backward_search_cost_a_nonneg.
