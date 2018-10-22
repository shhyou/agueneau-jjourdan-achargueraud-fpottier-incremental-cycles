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



From Coq Require Import ssreflect.

Ltac done ::= solve [autos~].

Require Import BigO.BigEnough.

Ltac case_max :=
  match goal with |- context [Z.max ?n ?m] =>
    destruct (Z.max_spec_le n m) as [(_ & ->) | (_ & ->)]
  end.

Require Import BigO.Filter.

Require Import PolTac.PolTac.
Global Transparent Z.mul Z.add Z.sub Z.div.
Global Transparent N.mul N.add N.sub N.div.
Global Transparent Nat.mul Nat.add Nat.sub Nat.div.
Global Transparent Zplus Zmult Zopp.

Arguments Z.add : simpl nomatch.
Arguments Z.mul : simpl nomatch.
Arguments Z.opp : simpl nomatch.

(* XXX close *)
Ltac big_close i :=
  instantiate (1 := 0) in (Value of i);
  exists i; reflexivity.

Lemma local_frame_with_credits : forall B H1 H2 (Q1: B->hprop) (F:~~B) H Q c1 c2,
  is_local F ->
  F H1 Q1 ->
  \$ c1 \* H ==> H1 \* H2 ->
  Q1 \*+ (\$ c2 \* H2) ===> Q ->
  F (\$ (c1 + c2) \* H) Q.
Proof.
  introv L F1 HI1 HI2.
  rewrite credits_split_eq.
  xapply F1. xchange HI1. hsimpl. xchange HI2. hsimpl.
Qed.

Ltac cfml_postcondition_contains_credits tt :=
  let Q := cfml_get_postcondition tt in
  lazymatch Q with
  | context [ \$ _ ] => constr:(true : bool)
  | _ => constr:(false : bool)
  end.

Ltac xapply_core H cont1 cont2 ::=
  forwards_nounfold_then H ltac:(fun K =>
    match cfml_postcondition_is_evar tt with
    | true => eapply local_frame; [ xlocal | sapply K | cont1 tt | try xok ]
    | false =>
      match cfml_postcondition_contains_credits tt with
      | true =>
        eapply local_frame_with_credits; [ xlocal | sapply K | cont1 tt | cont2 tt ]
      | false =>
        eapply local_frame_gc; [ xlocal | sapply K | cont1 tt | cont2 tt ]
      end
    end).

(* FIXME: this function is too specific to the hsimpl called after xapply in
   xapp? *)
(* Ltac hsimpl_inst_credits_cost_setup tt ::= *)
(*   match goal with *)
(*   | |- \$ ?cost ==> _ => is_evar cost; apply hsimpl_start_1 *)
(*   | |- \$ ?cost \* _ ==> _ => is_evar cost *)
(*   (* | |- \$ (?cost _) ==> _ => is_evar cost; apply hsimpl_start_1 *) *)
(*   (* | |- \$ (?cost _) \* _ ==> _ => is_evar cost *) *)
(*   (* these cases should not be necessary, because of refine_credits_preprocess? *) *)
(*   end; *)
(*   lazymatch goal with *)
(*   | |- _ ==> _ \* \$ _ => apply hsimpl_starify *)
(*   | |- _ ==> \$ _ \* _ => apply hsimpl_starify_left *)
(*   | |- _ ==> _ \* \$ _ \* _ => idtac *)
(*   (* FIXME? *) *)
(*   | |- _ ==> (_ \* \$ _) \* _ => apply hsimpl_assoc_right_1 *)
(*   | |- _ ==> (\$ _ \* _) \* _ => apply hsimpl_assoc_right_2 *)
(*   | |- _ ==> (_ \* \$ _ \* _) \* _ => apply hsimpl_assoc_right_3 *)
(*   (* *) *)
(*   | |- _ ==> ?Q => *)
(*     lazymatch Q with *)
(*     | context [ \$ _ ] => *)
(*       (* for example, if the credits are behind a Hexists... *) *)
(* (*          TODO: this is a workaround, find a better solution *) *)
(*       fail *)
(*     | _ \* _ => apply intro_zero_credits_right *)
(*     end *)
(*   end. *)

(* instantiate c with c1 + c2 *)
(* Lemma L : forall A B H1 (H2: A -> B -> hprop) c1 c2, *)
(*   exists c, *)
(*   \$ c \* H1 ==> Hexists x y, \$ c1 \* H2 x y \* \$ c2. *)
(* Abort. *)

(* PRE \$ xx \* \$ ?yy \* .. POST _ CODE _

  yy should be put in front before calling a reasoning rule w/ refine credits
*)

(* \$ ?c1 \* .. ==> Hexists x, \$ c2 \* .. *)
(* currently works by chance with standard hsimpl (because of hsimpl_find_same)
   if we avoid doing stupid stuff in hsimpl_inst_credits_cost_setup *)

(*
  \$ ?c1 \* .. ==> \$ c2 \* ..

  when unify c1 c2 fails

  -> subgoal: c1 <= c2
*)

(* Require Import BigO.Generic BigO.DominatedNary BigO.LimitNary. *)
Require Import BigO.LibZExtra.

Lemma visit_backward_spec :
  specO (product_filterType Z_filterType Z_filterType) ZZle
  (fun cost =>
    forall g G L M I,
    forall (source target: node) (m: mark) (fuel: int) visited_edge (stack: list node),
      0 <= fuel ->
      Inv G L I ->
      invb G L M m source target visited_edge stack nil ->
      app visit_backward [g target m fuel stack]
        PRE (\$ cost (fuel, fuel + length stack) \* g ~> GraphImpl G L M I)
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
  ) (fun '(m, n) => m + n).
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
  xcleanpat.
  xapp~ as ys. intros [incoming_nodup Hincoming].
  rewrites~ (>> Inv_incoming) in Hincoming.
  xfun as ifoldf. hide Sifoldf.

  (* pose_big step_cost int. *)
  (* pose_big stop_cost int. *)
  pose cred_inv fuel continue :=
    (Z.max 0 fuel * step_cost + if continue then stop_cost else 0).

  assert (Hcred_step: forall fuel, fuel > 0 ->
    cred_inv fuel true = cred_inv (fuel - 1) true + step_cost).
  { intros. unfold cred_inv. rewrite !Z.max_r //. by pols. }

  assert (Hcred_stop: forall fuel, fuel > 0 ->
    cred_inv fuel true = cred_inv fuel false + stop_cost).
  { intros. unfold cred_inv. rewrite !Z.max_r //. }

  assert (Hcred_nonneg: forall fuel continue,
    0 <= cred_inv fuel continue).
  { intros. unfold cred_inv.
    defer?: (0 <= step_cost) in _g. defer?: (0 <= stop_cost) in _g.
    case_if; math_nia. }

  (* Loop invariant for ifold *)
  pose invfuel := (fun (continue: bool) fuel =>
    if continue then 0 <= fuel
    else (mem target ys /\ 0 <= fuel) \/ fuel = -1
  ).

  xlet as [[stack'' fuel'] continue].
  (* eapply cred_pre_split. (* FIXME: ? *) *)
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
    { subst fuel'. xbreak~. subst invfuel. splits~. case_if~. case_if~. }
    { assert (0 < fuel') by math. clear C.
      xapps~. xif.
      { (* y = target *)
        subst y. xbreak~. subst invfuel. splits~. }
      xapps~. xapps~. xif.
      { (* M y = m *)
        (* FIXME: two credits in post under a Hexists. *)
        (* eapply cred_pre_split.  *)xcontinue~.
        subst invfuel. rewrite mkedges_cons in Hinvb'.
        split. applys~ invb_skip_marked x. splits~.
        { apply~ finite_union. apply~ finite_single. }
        { case_if~. case_if~. rewrite <-Hvis.
          rewrite~ card_disjoint_union_single. } }
      { (* Mark y and add it to the stack *)
        xapps~.
        (* eapply cred_pre_split.  *)xcontinue~.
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
      { repeat case_max; pols.
        - rewrite Hcred_step //. rewrite <-Hcred_nonneg. pols. defer in _g.
        - rewrite (Hcred_step fuel') //. pols. defer in _g.
        - rewrite (Hcred_step fuel') //. pols. defer in _g.
        - rewrite (Hcred_stop fuel') //. pols. defer in _g. } } }

  (* entering the loop *)
  { split. now applys~ invb_stack_pop. splits~. apply~ Hinvb. case_if~. }

  (* the rest of the program *)
  subst invfuel. xpull. intros ys' M' visited_edge' ys''.
  intros (Hinvb' & Hys'' & Hfuel' & Hmeasure & Hf & Hvis & Hx) Hys'.
  hide _g. hide Hcred_step. hide Hcred_stop. hide Hcred_nonneg.
  (* set cred_inv_rest := \$ cred_inv _ _. *)
  xmatch. xif. xrets. xif.
  { (* VB_Timeout *)
    xrets. (* subst cred_inv_rest. affine.  *)apply Hcred_nonneg.
    case_if~;[]. case_if~;[]. splits~; try now apply Hinvb'.
    rewrite <-Hvis. rewrites~ <-(>> edges_rev_card visited_edge').
    rewrite <-to_nat_le_nat_le, !to_nat_nat by math.
    applys~ card_le_of_incl. applys~ invb_visited_edge_at_level.
  }
  { (* VB_Found *)
    xrets. (* subst cred_inv_rest. affine.  *)apply Hcred_nonneg.
    case_if~;[]. case_if~;[].
    splits; try solve [apply Hinvb']. applys~ invb_target_notmarked.
    branches Hfuel'; [| false; math ]; unpack.
    applys~ rtclosure_r x. applys~ Hinvb'. }

  case_if~; []. subst ys'.
  (* Tail-recursive call *)
  (* set cred_inv_rest := \$ cred_inv _ _. *)
  (* stop_refine.  *)
  (* weaken. *) xapp~. now rew_list~.

  match goal with |- _ \* \$ ?c ==> _ \* _ =>
    enough (cost (fuel', fuel' + length stack'') - cred_inv fuel' true <= c) by admit
  end.

  unfold cred_inv.
  transitivity (cost (fuel, (fuel + length (x::stack')) - 1) - stop_cost).
  { admit. (* TODO *) }
  reflexivity.

  intros res. hpull; intros M'' (? & ? & ? & ?). hsimpl~.
  splits~. destruct~ res. by case_if~.

  (* etransitivity. apply Mcost. *)
  (* match goal with |- ZZle _ ?x => *)
  (*   evar (x1 : int); *)
  (*   evar (x2 : int); *)
  (*   unify x (x1, x2); *)
  (*   subst x1; subst x2 *)
  (* end. *)
  (* unfold ZZle. split. *)
  (* { assert (fuel' <= fuel) as -> by admit. reflexivity. } *)
  (* { apply Hmeasure. } *)
  (* assert (length stack' = length (x :: stack') - 1) as -> by rew_list~. *)
  (* rewrite Z.add_sub_assoc. reflexivity. *)

  simpl.
  assert (Hfs: 0 <= fuel + length stack) by rew_list~.
  generalize fuel (fuel + length stack) Hfuel Hfs. defer.

  (* intros res. hpull; intros M'' (? & ? & ? & ?). hsimpl~. *)
  (* unfold cred_inv. rewrite Z.max_r //. *)
  (* (* case_if~.  *) *)
  (* generalize fuel' Hfuel'. by defer. *)
  (* splits~. destruct~ res. by case_if~. *)

  (* { rewrite (Z.max_l 0 0) // (Z.max_r 0 fuel) // Z.add_0_r. *)
  (*   generalize fuel Hfuel. by defer. } *)
  close cost.

  begin defer assuming a b c.
  exists (fun '(x, y) => a * x + b * y + c).

  repeat split.
  { intros x y Hx Hy.
    defer?: (0 <= a). defer?: (0 <= b).
    repeat case_max; pols.
    - defer: (1 <= c). math_nia.
    - rewrite <-Hy. pols.
      defer?: (step_cost <= a). rewrite (Z.mul_comm a x). rewrite <-H1. pols. defer.
    -

  }



  exists (fun fuel : Z_filterType => fuel * step_cost + stop_cost).

  (* exists (fun fuel : Z_filterType => *)
  (*   Z.max *)
  (*     ((fuel * step_cost) + stop_cost) *)
  (*     (1 + Z.max 0 (Z.max (cost incoming_spec tt + (cost ifold_remaining_spec tt + ((fuel * step_cost) + stop_cost))) 0))). *)

  repeat split. math_lia.
  intros. repeat case_max.
  { deferred?: (0 <= step_cost). enough (1 <= stop_cost) by math_nia. defer. }
  { pols.


  math_lia.
  cleanup_cost.

  deferred?: (0 <= step_cost).
  Monotonic.monotonic. Dominated.dominated.

  end defer.
  exists_big step_cost int. exists_big stop_cost int. repeat split; big.
  big_close stop_cost. big_close step_cost.
Qed.

Hint Extern 1 (RegisterSpec visit_backward) =>
  Provide (provide_specO visit_backward_spec).

Lemma backward_traversal_spec :
  specZ [cost \in_O id] (
    forall g G L M (v w: node),
    v <> w ->
    v \in nodes G ->
    w \in nodes G ->
    L w <= L v ->
    app backward_traversal [g v w]
      PRE (\$ cost (L v) \* g ~> Graph G L M)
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
      )
  ).
Proof.
  xspecO_refine straight_line.
  introv Hvw Hv Hw Hlevels. xcf. xopen g. xpull. intros I HInv.
  xpay. xapp as freshmark. intros Hfreshmark.
  set p := \$ potential _ _.

  match goal with |- PRE _ \* \$ ?c \* ?H POST ?Q CODE ?C =>
    enough (PRE \$ c \* p \* H POST Q CODE C) by admit
  end.

  xspec. intro S. xapply S. autos.
  hsimpl_setup true.


  xapps~. xapps~.
  xapp~ as visit_res.
  { forwards~: Inv_levels HInv v. }
  { apply~ invb_init. intro x. fupdate_case. tauto.
    iff HH; now false~. }
  match goal with |- \$ ?c \* _ ==> _ \* \$ ?c2 =>
    enough (c <= c2) by admit
  end. set Lv := L v. reflexivity.

  intros M' (Hmarked & Hw_nomark & Hv_mark & Hres). xmatch.
  { (* visit_res = VB_Found *)
    xclose~ g.
    match goal with |- PRE ?X \* \$ ?c \* ?H POST ?Q CODE ?C =>
      enough (PRE \$ c \* X \* H POST Q CODE C) by admit
    end.
    xrets.
    apply use_path_reverse. eapply covariant_rtclosure; [| apply Hres].
    rel_crush. }
  { (* visit_res = VB_Timeout *)
    xcleanpat. xclose~ g.
    match goal with |- PRE ?X \* \$ ?c \* ?H POST ?Q CODE ?C =>
      enough (PRE \$ c \* X \* H POST Q CODE C) by admit
    end.
    xrets~. splits~.
    intros. applys~ exploit_reachable_incoming_level. }
  { (* visit_res = VB_Complete *)
    xcleanpat. xapps~. xrets. xif.
    { (* L w = L v *)
      xclose~ g.
    match goal with |- PRE ?X \* \$ ?c \* ?H POST ?Q CODE ?C =>
      enough (PRE \$ c \* X \* H POST Q CODE C) by admit
    end.
      xrets~. splits~.
      intro Hpath. forwards~: prove_path_reverse Hpath. forwards~: Hres w.
      applys~ Inv_reachable_same_level. }
    { (* L w <> L v *)
      xclose~ g.
    match goal with |- PRE ?X \* \$ ?c \* ?H POST ?Q CODE ?C =>
      enough (PRE \$ c \* X \* H POST Q CODE C) by admit
    end.
      xrets~. splits~.
      { intros. applys~ exploit_reachable_incoming_level. }
      { left. splits~. intros. forwards~: Inv_reachable_same_level. } } }

  cleanup_cost.
  Monotonic.monotonic. Dominated.dominated.
Qed.

End Backward_traversal.

Hint Extern 1 (RegisterSpec backward_traversal) =>
  Provide (provide_specO backward_traversal_spec).
