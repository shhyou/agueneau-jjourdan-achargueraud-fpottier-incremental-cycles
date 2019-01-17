Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

From Coq Require Import Reals.
From Coq.micromega Require Import Lra.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation.
Require Import ssreflect.
Require Import PolTac.PolTac.
Require Import elia.
Require Import BigO.CFMLBigO.

Require Import TLCBuffer LibRelationExtra CFIteration LibTacticsExtra.
Require Import GraphModel RawGraph Graph Paths.
Require Import GraphFunctionalInvariants GraphCostInvariants.
Require Import PowerTwoThird SqrtAsymptotics.

Require Import Backward_traversal_proof.
Require Import Forward_traversal_proof.

Open Scope set_scope.
Open Scope graph_scope.

Section Simple_sparse.

Context `{GM: GraphModel node}.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

Local Ltac auto_tilde ::= eauto with graph maths.
Local Ltac done ::= solve [autos~].

(******************************************************************************)

Lemma path_crossing_edge : forall G L x y,
  levels_pseudotopo G L ->
  L x < L y ->
  reachable (has_edge G) x y ->
  exists z1 z2,
    reachable (has_edge G) x z1 /\
    has_edge G z1 z2 /\
    reachable (has_edge G) z2 y /\
    L z1 < L y /\
    L z2 = L y.
Proof.
  introv LP Lxy.
  lets: ltac_mark. induction 1 using rtclosure_ind_l; gen_until_mark.
  { false. math. }
  { rename z into y. (* ?? *)
    intros z Exz Rzy Hind.
    tests: (L z < L y).
    { forwards~ (z1&z2&?): Hind. unpack.
      exists z1 z2. splits~. apply~ (>>rtclosure_l z). }
    { asserts: (L z = L y). { forwards~: pseudotopo_reachable. }
      clear C.
      exists x z. splits~. apply rtclosure_refl. } }
Qed.

Lemma enough_edges_below1: forall G L new_level x y z,
  x \in nodes G ->
  y \in nodes G ->
  (forall u,
      reachable (has_edge G) x u /\ L u = new_level \/ enough_edges_below G L u) ->
  ~ reachable (has_edge G) x y ->
  L x = new_level ->
  L y = new_level ->
  enough_edges_below (G \+> (y, x)) L z.
Proof.
  introv ? ? HLoR Hxy HLx HLy. forwards~ [(?&?)|?]: HLoR z;[].
  applys~ enough_edges_below_reachable x; [| now applys~ covariant_rtclosure].
  applys~ enough_edges_below_add_edge2.
  forwards~ [(?&?)|?]: HLoR y. false.
Qed.

Lemma enough_edges_below2: forall G L L' new_level x y z,
  x \in nodes G ->
  y \in nodes G ->
  L y <= card (coacc_edges_at_level G L (L y) y) ->
  (forall u, L' u = L u \/ reachable (has_edge G) x u) ->
  (reachable (has_edge G) x z /\ L' z = new_level \/ enough_edges_below G L' z) ->
  ~ reachable (has_edge G) x y ->
  L' x = new_level ->
  L' y + 1 = new_level ->
  enough_edges_below (G \+> (y, x)) L' z.
Proof.
  introv ? ? HEy HLoR HLoRz Hxy HLx HLy. forwards~ [(?&?)|?]: HLoRz;[].
  applys~ enough_edges_below_reachable x; [| now applys~ covariant_rtclosure].
  applys~ enough_edges_below_add_edge3.
  forwards~ [->|?]: HLoR y; [| now false].
  transitivity (card (coacc_edges_at_level G L (L y) y)); autos.
  applys~ card_le_of_incl'. apply coacc_edges_at_level_new_levels.
  intros u ? ?. forwards~ [?|?]: HLoR u. false. forwards~: rtclosure_trans.
Qed.

Hint Resolve Inv_pseudotopo.

Require Import BigO.HeapTactics.

Class GetFrame (h1 h2 h3 : hprop) :=
  MkGetFrame: h1 = h2 \* h3.

Class GetFrame' (h1 h2 h3 : hprop) :=
  MkGetFrame': GetFrame h1 h2 h3.

Instance GetFrame_of': forall h1 h2 h3,
  GetFrame' h1 h2 h3 ->
  GetFrame h1 h2 h3.
Proof. eauto. Qed.

Hint Mode GetFrame' ! - - : typeclass_instances.

Instance GetFrame'_star_l: forall h1 h1' f h2 h1'h2,
  GetFrame h1 h1' f ->
  Star h1' h2 h1'h2 ->
  GetFrame' (h1 \* h2) h1'h2 f.
Proof.
  introv -> <-. unfold GetFrame', GetFrame.
  rewrite -!star_assoc. fequal.
  now rewrite star_comm.
Qed.

Instance GetFrame'_star_r: forall h1 h2 h2' f h1h2',
  GetFrame h2 h2' f ->
  Star h1 h2' h1h2' ->
  GetFrame' (h1 \* h2) h1h2' f.
Proof.
  introv -> <-. unfold GetFrame', GetFrame.
  now rewrite -!star_assoc.
Qed.

Instance GetFrame_evar: forall h,
  IsEvar h ->
  GetFrame h \[] h.
Proof. introv _. unfold GetFrame. now rewrite star_neutral_l. Qed.

Lemma piggybank_split_for_later: forall h1 h1' p p1 p2 h2 h2' hf H p1h1' h2'H,
  GetCreditsEvar h1 h1' p ->
  GetFrame h2 h2' hf ->
  Unify p (p1 + p2) ->
  Unify hf (\$ ⟨p2⟩ \* H) ->
  Star (\$ ⟨p1⟩) h1' p1h1' ->
  Star h2' H h2'H ->
  p1h1' ==> h2'H ->
  h1 ==> h2.
Proof.
  introv -> -> -> -> <- <- HH. rewrite credits_split_eq credits_refine_eq.
  rewrite credits_refine_eq in HH. hchange HH. hsimpl.
Qed.

Ltac piggybank_split_for_later :=
  eapply piggybank_split_for_later; [ once (typeclasses eauto) .. |].

Definition add_edge_raw_cost G v w :=
  2 * potential_cst *
    (graph_potential_max (G \+> (v, w)) - graph_potential_max G + 1).

Lemma add_edge_spec_raw :
  sig (fun ψ₁_cst =>
  0 <= ψ₁_cst /\
  forall g G v w,
  v \in nodes G ->
  w \in nodes G ->
  app add_edge_or_detect_cycle [g v w]
    PRE (IsGraph g G \* \$ (ψ₁_cst * add_edge_raw_cost G v w))
    POST (fun (res: add_edge_result_) =>
      match res with
      | EdgeAdded => IsGraph g (G \+> (v, w))
      | EdgeCreatesCycle =>
        IsDegradedGraph g G \*
        \[ reachable (has_edge G) w v ]
      end)).
Proof.
  begin defer assuming ψ₁_cst in _g. exists ψ₁_cst. split; [defer|].
  introv Hv Hw. xcf.
  xchange IsGraph_open. xpull; => L M I HInv.
  weaken (ψ₁_cst * add_edge_raw_cost G v w). (* TODO: uconstr *)
  xpay.
  (* Specification for the [success] local function *)
  (* FIXME?: explicit cost *)
  xfun (fun success => forall M' L' I',
    Inv (G \+> (v, w)) L' (I_add_edge L' I' v w) ->
    app success [tt]
    PRE (\$ (cost raw_add_edge_spec tt + 1) \*
         \$ ϕ (G \+> (v, w)) L' \*
         IsRawGraph g G L' M' I')
    POST (fun (res: add_edge_result_) =>
      IsGraph g (G \+> (v, w)) \*
      \[ res = EdgeAdded ])
  ).
  { weaken (cost raw_add_edge_spec tt + 1). xpay. xapp~. xret~. 2: math.
    xchange~ IsGraph_close. }
  xapps~. xif.
  { (* v = w *)
    subst w. eapply xret_lemma. unfold IsDegradedGraph. xunfold_clean. hsimpl~.
    piggybank: *rhs. applys~ ϕ_nonneg. apply rtclosure_refl. }
  xapps~. xif as CC.
  { (* The edge is already in the graph *)
    rewrite~ add_edge_redundant. xchange~ IsGraph_close.
    (* FIXME *) eapply xret_lemma. hsimpl. piggybank: *rhs. }
  xapps~. xapps~. xif.
  { (* L w > L v *)
    xspec. intro S. xapply~ S; clear S.
    { apply~ Inv_add_edge.
      { intro. forwards~: Inv_pseudotopo_reachable w v. math. }
      { intro z. forwards~: Inv_edges_below z. } }
    { hsimpl. piggybank_split_for_later.
      piggybank: *.  apply Z.le_sub_le_add_l. unfold ϕ.
      rewrite card_edges_add_edge // plus_nat_eq_plus_int.
      transitivity (2 * potential_cst * (potential (G \+> (v, w)) L - potential G L + 1)). admit.
      rewrite delta_potential_add_edge //.
      forwards~: Inv_levels L v. lets: potential_cst_nonneg.
      transitivity (2 * potential_cst * (graph_potential_max (G \+> (v, w)) - graph_potential_max G)). math_nia.
      piggybank: * done. }

    xapp. hpull;=> ->.
    xchange IsGraph_close.
    { apply~ Inv_add_edge.
      { intro. forwards~: Inv_pseudotopo_reachable w v. math. }
      { intro z. forwards~: Inv_edges_below z. } }
    { piggybank_split_for_later. (* FIXME? *)
      piggybank: *.  apply Z.le_sub_le_add_l. unfold ϕ.
      rewrite card_edges_add_edge // plus_nat_eq_plus_int.
      transitivity (2 * potential_cst * (potential (G \+> (v, w)) L - potential G L + 1)). math_lia.
      rewrite delta_potential_add_edge //.
      forwards~: Inv_levels L v. lets: potential_cst_nonneg.
      transitivity (2 * potential_cst * (graph_potential_max (G \+> (v, w)) - graph_potential_max G)). math_nia.
      piggybank: * done. }
    { hsimpl~. piggybank: *rhs. } }


    assert (Inv (G \+> (v, w)) L (I_add_edge L I v w)).
    { apply~ Inv_add_edge.
      { intro. forwards~: Inv_pseudotopo_reachable w v. math. }
      { intro z. forwards~: Inv_edges_below z. } }
    xapp~. hpull; => ->. hsimpl. piggybank: *rhs. apply~ ϕ_nonneg. }



Lemma check_path_spec_raw :
  sigT (fun a =>
  sig (fun b =>
  0 <= a /\
  (forall g G L M I v w,
   let cost := (fun n => a * n + b) in
   v \in nodes G ->
   w \in nodes G ->
   Inv G L I ->
   app check_path [g v w]
     PRE (\$ cost (L v) \*
          \$ ϕ G L \*
          IsRawGraph g G L M I)
     POST (fun (b:bool) =>
       Hexists M' I' L', IsRawGraph g G L' M' I' \*
       if b then
         \[ reachable (has_edge G) w v ]
       else
         \$ ϕ G L'
         \* \[ Inv (G \+> (v, w)) L' (I_add_edge L' I' v w) ])))).
Proof.
  begin defer assuming a b in _g. exists a b. split; [ defer |].
  intros * ? ? HInv. xcf.
  weaken (cost (L v)). xpay. xapps~. xif.
  { (* v = w *)
    subst w. xrets. applys~ ϕ_nonneg. apply rtclosure_refl. }
  xapps~. xapps~. xif as CC.
  { (* L w > L v *)
    xrets. apply~ Inv_add_edge.
    { intro. forwards~: Inv_pseudotopo_reachable w v. math. }
    { intro z. forwards~: Inv_edges_below z. } }

  asserts~: (L w <= L v). clear CC.
  xapps~. xapp~ L as bres. now forwards~: Inv_levels L v.
  intros M' (HI & Hres). xmatch.
  { (* BackwardCyclic *)
    xrets~. applys~ ϕ_nonneg. }
  { (* BackwardAcyclic *)
    xrets. unpack. apply~ Inv_add_edge.
    intro z. forwards~: Inv_edges_below z. }

  { (* BackwardForward *)
    destruct Hres as (Hres1 & Hres2 & Hres3 & Hres4).
    xlet as fres. xapp_no_simpl; try hsimpl; autos~.
    { branches; math. }
    { piggybank: *rhs. }
    xpull. intros L' I' (HL'w & HL'). xmatch.
    { (* ForwardCyclic *)
      xpull. intros (t&Ht1&Ht2). xrets.
      applys~ (>> rtclosure_trans t). applys~ Hres3. }
    { (* ForwardCompleted *)
      xpull. intros (Rnomark & HI'). xrets.
      destruct Hres4 as [(Lwv & Lv & RLv) | (Lv & HEv)].
      { assert (~ reachable (has_edge G) w v).
        { intro Rwv. forwards~ (z1&z2&?): path_crossing_edge L w v.
          unpack. forwards~: Rnomark z1 z2. }
        assert (L' v = new_level).
        { forwards~ [?|?]: HL' v. false. }
        apply~ Inv_add_edge. intro. applys~ enough_edges_below1. apply HI'. }

      { assert (~ reachable (has_edge G) w v).
        { intro Rwv. forwards~ [|(z&?&?)]: rtclosure_inv_r Rwv.
          forwards~: Rnomark z v. forwards~: Inv_pseudotopo L z v. }
        assert (L' v + 1 = new_level).
        { forwards~ [?|?]: HL' v. false. }
        apply~ Inv_add_edge. intro. applys~ enough_edges_below2. apply HI'. } } }

  rewrite /cost (Z.max_l 0 0) // Z.add_0_r.
  rewrite -/backward_traversal_cost_b -/backward_traversal_cost_a.
  defer ->: (a = backward_traversal_cost_a).
  repeat case_max; pols; try defer;
  lets Ha: backward_traversal_cost_a_nonneg;
  rewrite -(Inv_levels _ v) // (Z.mul_comm _ 1) -Ha //; defer.
  end defer. exists backward_traversal_cost_a. (* (*elia*) FIXME *)
  begin defer assuming b. exists b.
  split; [apply backward_traversal_cost_a_nonneg|].
  split; [reflexivity|]. defer. end defer. elia.
Qed.

Definition check_path_cost_a :=
  projT1 check_path_spec_raw.
Definition check_path_cost_b :=
  proj1_sig (projT2 check_path_spec_raw).
Definition check_path_cost_a_nonneg : 0 <= check_path_cost_a :=
  proj1 (proj2_sig (projT2 check_path_spec_raw)).
Definition check_path_spec :=
  proj2 (proj2_sig (projT2 check_path_spec_raw)).

Hint Resolve check_path_cost_a_nonneg.

Hint Extern 1 (RegisterSpec check_path) =>
  Provide check_path_spec.


Lemma add_edge_spec_raw :
  sig (fun ψ₁_cst =>
  0 <= ψ₁_cst /\
  forall g G v w,
  v \in nodes G ->
  w \in nodes G ->
  app add_edge [g v w]
    PRE (IsGraph g G \*
         \$ (ψ₁_cst * graph_potential_max (G \+> (v, w)) + ψ₁_cst))
    POST (fun (res: add_edge_result_) =>
      \$ (ψ₁_cst * graph_potential_max G) \*
      match res with
      | Ok => IsGraph g (G \+> (v, w))
      | Cycle =>
        IsDegradedGraph g G \*
        \[ reachable (has_edge G) w v ]
      end)).
Proof.
  begin defer assuming ψ₁_cst in _g. exists ψ₁_cst. split; [defer|].
  introv Hv Hw. xcf.
  xchange IsGraph_open. xpull;=> L M I HInv.
  weaken (ψ₁_cst * graph_potential_max (G \+> (v, w)) + ψ₁_cst). (* TODO: uconstr *)
  xpay. xapps~. xif_guard.
  (*piggybank+ (ψ₁_cst * graph_potential_max G).*)
  (*xret.*) (* FIXME *)
  eapply xret_lemma.
  (* The edge is already in the graph *)
  { rewrite add_edge_redundant; autos~. xchange~ IsGraph_close. hsimpl~. piggybank: *rhs. }
  xapp~ as has_path. intros M' I' L'. destruct has_path.
  { (* Cycle *)
    xpull;=> Hpath. xif.
    eapply xret_lemma.
    (* FIXME? xclose g (conflicting folding hints)
       / xunfolds DegradedGraph (fails) *)
    unfold IsDegradedGraph. xunfold_clean. hsimpl~.
    piggybank: *rhs.
    (* xrets~. *) (* FIXME *) }
  { (* Ok *)
    xpull;=> HInv'. xif. xapps~.
    (* FIXME; see overloaded "xclose" in CFMLBigO.v *)
    xchange_base ltac:(fun tt => hsimpl; hsimpl_cleanup_trysolve) IsGraph_close __. autos.
    { piggybank_split_for_later. (* FIXME? *)
      piggybank: *. apply Z.le_sub_le_add_l. unfold ϕ.
      rewrite card_edges_add_edge // plus_nat_eq_plus_int.
      transitivity (2 * potential_cst * (potential (G \+> (v, w)) L' - potential G L' + 1)). math_lia.
      rewrite delta_potential_add_edge //.
      forwards~: Inv_levels L' v. lets: potential_cst_nonneg.
      transitivity (2 * potential_cst * (graph_potential_max (G \+> (v, w)) - graph_potential_max G)). math_nia.
      piggybank: * done. }
    (*xrets~.*)
    eapply xret_lemma. hsimpl~. piggybank: *rhs.
  }

  rewrite -/check_path_cost_b -/check_path_cost_a.
  set Δ := graph_potential_max (G \+> (v, w)) - graph_potential_max G.
  assert (HLv: ~ has_edge G v w -> L v <= Δ).
  { intros.
    transitivity (level_upper_bound (card (edges G)) (card (nodes G))).
    { applys~ Inv_level_upper_bound. }
    { rewrite /Δ /graph_potential_max card_edges_add_edge // nodes_add_edge.
      rewrite plus_nat_eq_plus_int //=.
      apply delta_potential_max_add_edge. math. } }
  assert (HΔ: ~ has_edge G v w -> 0 <= Δ).
  { intros.
    rewrite /Δ /graph_potential_max card_edges_add_edge // nodes_add_edge.
    rewrite plus_nat_eq_plus_int //= -Z.le_add_le_sub_l Z.add_0_r.
    apply~ potential_max_mono_l. }
  case_if.
  { deferred?: (0 <= ψ₁_cst). rewrite add_edge_redundant //. pols. defer. }
  { eapply (Z.le_le_sub_lt (ψ₁_cst * graph_potential_max G)). reflexivity. ring_simplify.
    repeat case_max; ring_simplify.
    { transitivity (ψ₁_cst * Δ + ψ₁_cst); [| subst Δ; math_lia]. ring_simplify.
      rewrite HLv //.
      eapply (Z.le_le_sub_lt (2 * potential_cst * Δ + check_path_cost_a * Δ)). reflexivity.
      ring_simplify.
      transitivity ((ψ₁_cst - 2 * potential_cst - check_path_cost_a) * Δ + ψ₁_cst); [| math_lia].
      rewrite -HΔ //. pols. defer. defer. }
    { transitivity (ψ₁_cst * Δ + ψ₁_cst); [| unfold Δ; math_lia].
      rewrite HLv //.
      eapply (Z.le_le_sub_lt (check_path_cost_a * Δ)). reflexivity. ring_simplify.
      transitivity ((ψ₁_cst - check_path_cost_a) * Δ + ψ₁_cst); [| math_lia].
      rewrite -HΔ //. pols. defer. defer. } }

  end defer. elia.
Qed.

Definition ψ₁_cst : Z := proj1_sig add_edge_spec_raw.
Definition ψ₁_cst_nonneg : 0 <= ψ₁_cst := proj1 (proj2_sig add_edge_spec_raw).
Definition add_edge_raw_spec := proj2 (proj2_sig add_edge_spec_raw).
Hint Resolve ψ₁_cst_nonneg.

Lemma add_node_spec_raw :
  sig (fun ψ₂_cst =>
  0 <= ψ₂_cst /\
  forall g G v,
  v \notin nodes G ->
  app add_node [g v]
    PRE (IsGraph g G \*
         \$ (ψ₂_cst * graph_potential_max (G \++ v) + ψ₂_cst))
    POST (fun (_:unit) =>
      IsGraph g (G \++ v) \*
      \$ (ψ₂_cst * graph_potential_max G))).
Proof.
  begin defer assuming ψ₂_cst in _g. exists ψ₂_cst. split; [defer|].
  intros * Hv. xcf. xchange IsGraph_open. xpull;=> L M I HInv.
  weaken (ψ₂_cst * graph_potential_max (G \++ v) + ψ₂_cst).
  xpay. xapps~. xif. { stop_refine. false. }
  xapps~.
  { xchange IsGraph_close.
    { applys~ Inv_add_node. }
    { piggybank_split_for_later.
      piggybank: *. apply Z.le_sub_le_add_l. unfold ϕ.
      rewrite edges_add_node.
      transitivity (2 * potential_cst * (potential (G \++ v) L - potential G L)). math_lia.
      rewrite delta_potential_add_node. piggybank: * done. }
    { hsimpl~. piggybank: *rhs. } }

  set Δ := graph_potential_max (G \++ v) - graph_potential_max G.
  assert (HΔ: 0 <= Δ).
  { rewrite /Δ /graph_potential_max edges_add_node -Z.le_add_le_sub_l Z.add_0_r.
    apply~ potential_max_mono_r. rewrite card_nodes_add_node //. }
  deferred;intros.
  repeat case_max; ring_simplify.
  { eapply (Z.le_le_sub_lt (ψ₂_cst * graph_potential_max G)). reflexivity. ring_simplify.
    transitivity (ψ₂_cst * Δ + ψ₂_cst); [| subst Δ; math_lia].
    eapply (Z.le_le_sub_lt (2 * potential_cst * Δ)). reflexivity. ring_simplify.
    transitivity ((ψ₂_cst - 2 * potential_cst) * Δ + ψ₂_cst); [| math_lia].
    rewrite -HΔ. pols. defer. defer. }
  { rewrite /graph_potential_max -potential_max_nonneg //. pols. defer. }

  end defer. elia.
Qed.

Definition ψ₂_cst : Z := proj1_sig add_node_spec_raw.
Definition ψ₂_cst_nonneg : 0 <= ψ₂_cst := proj1 (proj2_sig add_node_spec_raw).
Definition add_node_raw_spec := proj2 (proj2_sig add_node_spec_raw).
Hint Resolve ψ₂_cst_nonneg.

Definition ψ_cst :=
  Z.max ψ₁_cst ψ₂_cst.

Definition ψ (m n : Z) :=
  ψ_cst * (potential_max m n + m + n).

Theorem add_edge_spec : forall g G v w,
  v \in nodes G ->
  w \in nodes G ->
  app add_edge [g v w]
    PRE (IsGraph g G \*
         \$ (ψ (card (edges G) + 1) (card (nodes G)) -
             ψ (card (edges G)) (card (nodes G))))
    POST (fun (res: add_edge_result_) =>
      match res with
      | Ok =>
        IsGraph g (G \+> (v, w))
      | Cycle =>
        IsDegradedGraph g G \*
        \[ reachable (has_edge G) w v ]
      end).
Proof.
  intros. xapply~ add_edge_raw_spec. hsimpl_credits.
  (* TODO FIXME: merge credits *)
  intros res. rewrite star_neutral_r -(star_comm (\$ _)) star_assoc credits_join_eq.
  hsimpl_credits.
  rewrite le_zarith -/ψ₁_cst.
  assert (Hψ: ψ₁_cst <= ψ_cst). { unfold ψ_cst. math_lia. }
  tests: ((v, w) \in edges G).
  { rewrite /ψ /graph_potential_max nodes_add_edge add_edge_redundant //.
    set P := potential_max (card (edges G)) (card (nodes G)).
    set P' := potential_max (card (edges G) + 1) (card (nodes G)).
    ring_simplify.
    assert (HP': P <= P'). { subst P P'. apply~ potential_max_mono_l. }
    transitivity (ψ_cst * (P' - P)); [| math_lia].
    lets: ψ₁_cst_nonneg. math_nia. }
  { rewrite /ψ /graph_potential_max nodes_add_edge card_edges_add_edge //.
    rewrite !Z.mul_add_distr_l.
    rewrite plus_nat_eq_plus_int.
    ring_simplify.
    set P := potential_max (card (edges G)) (card (nodes G)).
    set P' := potential_max (card (edges G) + 1) (card (nodes G)).
    assert (P <= P'). { subst P P'. apply~ potential_max_mono_l. }
    lets: ψ₁_cst_nonneg. math_nia. }
Qed.

Theorem add_node_spec : forall g G v,
  v \notin nodes G ->
  app add_node [g v]
    PRE (IsGraph g G \*
         \$ (ψ (card (edges G)) (card (nodes G) + 1) -
             ψ (card (edges G)) (card (nodes G))))
    POST (fun (_:unit) => IsGraph g (G \++ v)).
Proof.
  intros. xapply~ add_node_raw_spec.
  hsimpl_credits. (* hsimpl / hsimpl_credits FIXME? *)
  rewrite -/ψ₂_cst. (* TODO FIXME: merge credits *)
  intros _.
  rewrite -(star_assoc _ (\$ _)).
  rewrite star_neutral_r.
  rewrite credits_join_eq.
  hsimpl.
  rewrite le_zarith.
  assert (Hψ: ψ₂_cst <= ψ_cst). { unfold ψ_cst. math_lia. }
  rewrite /ψ /graph_potential_max edges_add_node card_nodes_add_node //.
  rewrite !Z.mul_add_distr_l plus_nat_eq_plus_int. ring_simplify.
  set P := potential_max (card (edges G)) (card (nodes G)).
  set P' := potential_max (card (edges G)) (card (nodes G) + 1).
  enough (0 <= ψ_cst * (P' - P) - ψ₂_cst * (P' - P)) by math_lia.
  assert (P <= P'). { rewrite /P /P'. applys~ potential_max_mono_r. }
  lets: ψ₂_cst_nonneg. math_nia.
Qed.

Lemma dominated_mul_1 f g :
  dominated (product_filterType Z_filterType Z_filterType)
    (fun '(_, _) => 1)
    (fun '(m, n) => g m n) ->
  dominated (product_filterType Z_filterType Z_filterType)
    (fun '(m, n) => f m n)
    (fun '(m, n) => f m n * g m n).
Proof.
  intros. eapply dominated_transitive with (fun '(m, n) => f m n * 1).
  now dominated. apply_nary dominated_mul_nary. reflexivity. assumption.
Qed.

Lemma limit_Int_part :
  limit R_filterType Z_filterType Int_part.
Proof.
  rewrite limitP. intros P HP.
  rewrite ZP in HP. destruct HP as [n0 HP].
  rewrite RP. exists (IZR n0 + 1)%R. intros x Hx.
  apply HP, le_IZR. forwards: Int_part_lower x. lra.
Qed.

Lemma limit_Rpower_l : forall p,
  (0 < p)%R ->
  limit R_filterType R_filterType (fun (x:R) => Rpower x p).
Proof.
  intros p Hp. rewrite limitP. intros P HP.
  rewrite RP in HP. destruct HP as [x0 HP].
  rewrite RP.
  lets Hx1 : (Rmax_r 1 x0). lets Hx1' : (Rmax_l 1 x0).
  set (x1 := Rmax 1 x0) in *.
  exists (Rpower x1 (1/p)). intros x Hx. apply HP.
  apply Rle_trans with x1; auto.
  forwards HH: Rle_Rpower_l (Rpower x1 (1/p)) x p. lra.
  { split; try lra. unfold Rpower. apply exp_pos. }
  rewrite Rpower_mult in HH.
  rewrite /Rdiv Rmult_1_l Rinv_l in HH. lra. rewrite Rpower_1 in HH. lra.
  auto.
Qed.

Lemma limit_IZR :
  limit Z_filterType R_filterType IZR.
Proof.
  rewrite limitP. intros P HP.
  rewrite RP in HP. destruct HP as [x0 HP].
  rewrite ZP. exists (Int_part x0 + 1). intros n Hn.
  apply HP. apply IZR_le in Hn. rewrite plus_IZR in Hn.
  forwards: Int_part_lower x0. lra.
Qed.

Lemma dominated_1_sqrt_pow23 :
  dominated (product_filterType Z_filterType Z_filterType)
    (fun '(m, _) => 1)
    (fun '(m, n) => Z.min (Z.sqrt_up m) (Int_part (Rpower (IZR n) (2/3)))).
Proof.
  apply_nary dominated_min_distr_nary.
  { apply_nary dominated_cst_limit_nary. limit. }
  { limit. apply_nary dominated_cst_limit_nary.
    limit. eapply limit_comp with R_filterType; [| apply limit_Int_part].
    eapply limit_comp with (B:=R_filterType) (g := fun (x:R) => Rpower x (2/3)).
    2: now apply limit_Rpower_l; lra.
    apply limit_IZR. }
Qed.

Lemma Rpower_nonneg: forall (x y: R),
  (0 <= Rpower x y)%R.
Proof. intros. unfold Rpower. apply Rlt_le, exp_pos. Qed.

Lemma dominated_product_lift2 A B f g :
  dominated B f g ->
  dominated (product_filterType A B) (fun '(_, x) => f x) (fun '(_, x) => g x).
Proof.
  intros [c U]. exists c.
  (* FIXME? apply ultimately_lift2. *)
  eapply filter_closed_under_inclusion. apply ultimately_lift2. apply U.
  intros [? ?]. auto.
Qed.

Lemma dominated_level_upper_bound :
  dominated
    (product_filterType Z_filterType Z_filterType)
    (fun '(m, n) => level_upper_bound m n)
    (fun '(m, n) => Z.min (Z.sqrt_up m) (Int_part (Rpower (IZR n) (2/3)))).
Proof.
  unfold level_upper_bound.
  apply_nary dominated_sum_distr_nary; [| apply dominated_1_sqrt_pow23].
  apply_nary dominated_min_nary;
    [ apply filter_universe_alt; intros [? ?] .. | | ];
    try apply Z.sqrt_up_nonneg;
    [ apply Int_part_nonneg, power_two_third_nonneg
    | apply Int_part_nonneg, Rpower_nonneg | ..].
  { apply_nary dominated_sqrt_up_nary.
    { apply ultimately_lift1. ultimately_greater. }
    { dominated. } }
  { apply dominated_product_lift2. unfold power_two_third.
    transitivity (fun x : Z_filterType => Int_part (Rpower (3/2 * IZR x) (2/3))).
    { apply dominated_ultimately_eq. rewrite ZP. exists 1.
      intros n Hn. case_if; [| trivial]. false. forwards: IZR_le Hn. lra. }
    etransitivity.
    { apply dominated_ultimately_eq. exists 1. intros. rewrite -Rpower_mult_distr.
      lra. forwards~: IZR_le. lra. reflexivity. }
    admit. (* TODO *) }
Qed.

Lemma dominated_potential_max :
  dominated
    (product_filterType Z_filterType Z_filterType)
    (fun '(m, n) => potential_max m n)
    (fun '(m, n) => m * Z.min (Z.sqrt_up m) (Int_part (Rpower (IZR n) (2/3)))).
Proof.
  unfold potential_max. dominated. apply dominated_level_upper_bound.
Qed.

Theorem dominated_ψ :
  dominated
    (product_filterType Z_filterType Z_filterType)
    (fun '(m, n) => ψ m n)
    (fun '(m, n) => m * Z.min (Z.sqrt_up m) (Int_part (Rpower (IZR n) (2/3))) + n).
Proof.
  unfold ψ.
  transitivity (fun '(m, n) => ψ_cst * (potential_max m n + m) + ψ_cst * n).
  { apply dominated_eq. intros [m n]. math_lia. }
  apply_nary dominated_sum_nary; try solve [dominated].
  { rewrite -/(product_filterType Z_filterType Z_filterType) productP.
    do 2 exists (fun n => 0 <= n). repeat split; try solve [ultimately_greater].
    intros x y ? ?. forwards: Z.sqrt_up_nonneg x.
    forwards: Int_part_nonneg (Rpower (IZR y) (2/3)).
    now apply Rpower_nonneg. math_nia. }
  { rewrite -/(product_filterType Z_filterType Z_filterType) productP.
    do 2 exists (fun n => 0 <= n). repeat split; ultimately_greater. }
  { dominated.
    apply_nary dominated_sum_distr_nary;
      [| apply dominated_mul_1, dominated_1_sqrt_pow23 ].
    apply dominated_potential_max. }
Qed.

End Simple_sparse.
