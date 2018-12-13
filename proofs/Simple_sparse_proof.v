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
Require Import ssreflect.
Require Import PolTac.PolTac.
Require Import elia.

Require Import TLCBuffer LibRelationExtra CFIteration LibTacticsExtra.
Require Import GraphModel GraphImpl GraphInv Graph Paths.

Require Import Backward_traversal_proof.
Require Import Forward_traversal_proof.

Require Import BigO.CFMLBigO.

Open Scope set_scope.
Open Scope graph_scope.

Section Simple_sparse.

Context `{GM: GraphModel node}.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

Ltac auto_tilde ::= eauto with graph maths.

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

Lemma reachable_edge_to_upd_below : forall G L new_level x y,
  levels_pseudotopo G L ->
  L x < new_level ->
  L y < new_level ->
  reachable (has_edge G) x y ->
  reachable (edge_to_upd G L new_level) x y.
Proof.
  introv LP Lx Ly.
  lets: ltac_mark. induction 1 using rtclosure_ind_l; gen_until_mark.
  { apply rtclosure_refl. }
  { intros y Hxy Ryz Hind.
    forwards~: LP x y.
    forwards~: pseudotopo_reachable y z.
    forwards~: Hind. applys~ rtclosure_l. }
Qed.

Hint Resolve Inv_pseudotopo.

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

Lemma check_path_spec_raw :
  sigT (fun a =>
  sig (fun b =>
  0 <= a /\
  (forall g G L M x y,
   let cost := (fun n => a * n + b) in
   x \in nodes G ->
   y \in nodes G ->
   app check_path [g x y]
     PRE (\$ cost (L y) \* g ~> Graph G L M)
     POST (fun (b:bool) =>
       Hexists M' I' L', g ~> GraphImpl G L' M' I' \*
       if b then
         \[ reachable (has_edge G) x y ]
       else
         \$ ϕ G L'
         \* \[ ~ reachable (has_edge G) x y
            /\ L' y <= L' x
            /\ Inv0 G L' I'
            /\ (forall z, enough_edges_below (G \+> (y, x)) L' z)])))).
Proof.
  begin defer assuming a b in _g. exists a b. split; [ defer |].
  intros. xcf. xopen g. xpull; intros I HInv.
  weaken (cost (L y)). xpay. xapps~. xif.
  { (* x = y *)
    subst y. xrets. applys~ ϕ_nonneg. apply rtclosure_refl. }
  xapps~. xapps~. xif as CC.
  { (* L x > L y *)
    xrets. splits~.
    { intro. forwards~: Inv_pseudotopo_reachable x y. math. }
    { intro z. forwards~: Inv_edges_below z. } }

  asserts~: (L x <= L y). clear CC.
  xapp~ L as bres.
  intros M' (HI & Hres). xmatch.
  { (* B_Found *)
    xrets~. applys~ ϕ_nonneg. }
  { (* B_Done *)
    xrets. unpack. splits~.
    intro z. forwards~: Inv_edges_below z. }
  { (* B_Continue *)
    destruct Hres as (Hres1 & Hres2 & Hres3 & Hres4).
    xlet as fres. xapp_no_simpl; try hsimpl; autos~.
    { branches; math. }
    { unfold ϕ. rewrite Z.mul_add_distr_l credits_split_eq.
      hsimpl. piggybank: *rhs. }
    xpull. intros L' I' (HL'x & HL'). xmatch.
    { (* F_FoundPath *)
      xpull. intros (t&Ht1&Ht2). xrets.
      applys~ (>> rtclosure_trans t). applys~ Hres3. }
    { (* F_Done *)
      xpull. intros (Rnomark & HI' & Henough). xrets.
      { unfold ϕ. rewrite Z.mul_add_distr_l credits_split_eq. hsimpl. }
      destruct Hres4 as [(Lxy & Ly & RLy) | (Ly & HEy)].
      { assert (~ reachable (has_edge G) x y).
        { intro Rxy.
          forwards~ (z1&z2&?): path_crossing_edge L x y.
          unpack. forwards~: Rnomark z2.
          { applys (>> rtclosure_r z1); [| now unfolds~].
            applys~ reachable_edge_to_upd_below. } }
        assert (L' y = new_level).
        { forwards~ [?|?]: HL' y. false. }
        splits~;[]. intro z. applys~ enough_edges_below1. }

      { assert (~ reachable (has_edge G) x y).
        { intro Rxy. forwards~: Rnomark y. applys~ reachable_edge_to_upd_below. }
        assert (L' y + 1 = new_level).
        { forwards~ [?|?]: HL' y. false. }
        splits~;[]. intro. applys~ enough_edges_below2. } } }

  rewrite /cost (Z.max_l 0 0) // Z.add_0_r.
  rewrite -/backward_traversal_cost_b -/backward_traversal_cost_a.
  defer ->: (a = backward_traversal_cost_a).
  repeat case_max; pols; try defer;
  lets Ha: backward_traversal_cost_a_nonneg;
  rewrite -(Inv_levels _ y) // (Z.mul_comm _ 1) -Ha //; defer.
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

Hint Extern 1 (RegisterSpec check_path) =>
  Provide check_path_spec.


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

Lemma add_edge_nodes_spec_raw :
  sig (fun ψ_cst =>
  0 <= ψ_cst /\
  forall g G L M v w,
  v \in nodes G ->
  w \in nodes G ->
  app add_edge_nodes [g v w]
    PRE (g ~> Graph G L M \*
         \$ (ψ_cst * graph_potential_max (G \+> (v, w)) + ψ_cst))
    POST (fun (res: add_edge_result_) =>
      \$ (ψ_cst * graph_potential_max G) \*
      match res with
      | Ok => Hexists L' M',
        g ~> Graph (G \+> (v, w)) L' M'
      | Cycle => Hexists L' M' I',
        g ~> GraphImpl G L' M' I' \*
        \[ reachable (has_edge G) w v ]
      end)).
Proof.
  begin defer assuming ψ_cst in _g. exists ψ_cst. split; [defer|].
  introv Hv Hw. xcf.
  xopen g. xpull;=> I HInv.
  weaken (ψ_cst * graph_potential_max (G \+> (v, w)) + ψ_cst). (* TODO: uconstr *)
  xpay. xapps~. xclose~ g. xif as Cvw.
  (*piggybank+ (ψ_cst * graph_potential_max G).*)
  (*xret.*) (* FIXME *)
  eapply xret_lemma.
  (* The edge is already in the graph *)
  { rewrite add_edge_redundant; autos~. hsimpl~. piggybank: *rhs. }
  xguard Cvw. xapp~ as has_path. intros M' I' L'. destruct has_path.
  { (* Cycle *)
    xpull;=> Hpath. xif.
    eapply xret_lemma. hsimpl~. piggybank: *rhs.
    (* xrets~. *) (* FIXME *)}
  { (* Ok *)
    xpull;=> (Hnopath & HLxy & HI0 & Henough). xif.
    xapps~.
    xclose g.
    { applys~ Inv_add_edge. }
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
  { eapply (Z.le_le_sub_lt (ψ_cst * graph_potential_max G)). reflexivity. ring_simplify.
    repeat case_max; ring_simplify.
    { transitivity (ψ_cst * Δ + ψ_cst); [| subst Δ; math_lia]. ring_simplify.
      rewrite HLv //; [| apply check_path_cost_a_nonneg ]. (* TODO: Hint? *)
      eapply (Z.le_le_sub_lt (2 * potential_cst * Δ + check_path_cost_a * Δ)). reflexivity.
      ring_simplify.
      transitivity ((ψ_cst - 2 * potential_cst - check_path_cost_a) * Δ + ψ_cst); [| math_lia].
      rewrite -HΔ //. pols. defer. defer. }
    { transitivity (ψ_cst * Δ + ψ_cst); [| unfold Δ; math_lia].
      rewrite HLv //; [| apply check_path_cost_a_nonneg].
      eapply (Z.le_le_sub_lt (check_path_cost_a * Δ)). reflexivity. ring_simplify.
      transitivity ((ψ_cst - check_path_cost_a) * Δ + ψ_cst); [| math_lia].
      rewrite -HΔ //. pols. defer. defer. }
    { transitivity (ψ_cst * Δ + ψ_cst); [| unfold Δ; math_lia].
      rewrite -HΔ //. pols. defer. defer. } }
  { deferred?: (0 <= ψ_cst).
    rewrite Z.max_l. { rewrite /graph_potential_max -potential_max_nonneg //. }
    rewrite add_edge_redundant //. pols. defer. }

  end defer. elia.
Qed.

Definition ψ_cst : Z := proj1_sig add_edge_nodes_spec_raw.
Definition ψ_cst_nonneg : 0 <= ψ_cst := proj1 (proj2_sig add_edge_nodes_spec_raw).
Definition add_edge_nodes_raw_spec := proj2 (proj2_sig add_edge_nodes_spec_raw).

Definition ψ (m n : Z) :=
  ψ_cst * (potential_max m n + m).

Lemma add_edge_nodes_spec : forall g G L M v w,
  v \in nodes G ->
  w \in nodes G ->
  app add_edge_nodes [g v w]
    PRE (g ~> Graph G L M \*
         \$ ψ (card (edges G) + 1) (card (nodes G)))
    POST (fun (res: add_edge_result_) =>
      \$ ψ (card (edges G)) (card (nodes G)) \*
      match res with
      | Ok => Hexists L' M',
        g ~> Graph (G \+> (v, w)) L' M'
      | Cycle => Hexists L' M' I',
        g ~> GraphImpl G L' M' I' \*
        \[ reachable (has_edge G) w v ]
      end).
Proof.
  intros. xapply~ add_edge_nodes_raw_spec. hsimpl_credits. hsimpl_credits.
  rewrite le_zarith.
  rewrite -/ψ_cst /ψ /graph_potential_max nodes_add_edge.
  forwards Hpot:
    potential_max_mono_l (card (edges (G \+> (v, w)))) (card (edges G) + 1)
                         (card (nodes G)).
  { tests: ((v, w) \in edges G).
    - rewrite add_edge_redundant //.
    - rewrite card_edges_add_edge // /has_edge //. }
  lets: ψ_cst_nonneg. math_nia.
Qed.

From Coq Require Import Reals.

Lemma dominated_min A f1 f2 g1 g2 :
  ultimately A (fun (x:A) => 0 <= f1 x) ->
  ultimately A (fun (x:A) => 0 <= f2 x) ->
  ultimately A (fun (x:A) => 0 <= g1 x) ->
  ultimately A (fun (x:A) => 0 <= g2 x) ->
  dominated A f1 g1 ->
  dominated A f2 g2 ->
  dominated A (fun (x:A) => Z.min (f1 x) (f2 x)) (fun (x:A) => Z.min (g1 x) (g2 x)).
Proof.
  intros Pf1 Pf2 Pg1 Pg2 D1 D2.
  forwards (c1 & c1_pos & U1): dominated_nonneg_const D1.
  forwards (c2 & c2_pos & U2): dominated_nonneg_const D2.
  exists (Z.max c1 c2).
  revert Pf1 Pf2 Pg1 Pg2 U1 U2; filter_closed_under_intersection.
  introv (? & ? & ? & ? & ? & ?).
  math_nia.
Qed.

Lemma dominated_min_nary domain N f1 f2 g1 g2 :
  ultimately (nFilterType domain N) (Fun' (fun p => 0 <= Generic.App f1 p)) ->
  ultimately (nFilterType domain N) (Fun' (fun p => 0 <= Generic.App f2 p)) ->
  ultimately (nFilterType domain N) (Fun' (fun p => 0 <= Generic.App g1 p)) ->
  ultimately (nFilterType domain N) (Fun' (fun p => 0 <= Generic.App g2 p)) ->
  dominated (nFilterType domain N) (Uncurry f1) (Uncurry g1) ->
  dominated (nFilterType domain N) (Uncurry f2) (Uncurry g2) ->
  dominated (nFilterType domain N)
    (Fun' (fun p => Z.min (Generic.App f1 p) (Generic.App f2 p)))
    (Fun' (fun p => Z.min (Generic.App g1 p) (Generic.App g2 p))).
Proof. prove_nary dominated_min. Qed.

Lemma dominated_min_distr A f g1 g2 :
  dominated A f g1 ->
  dominated A f g2 ->
  dominated A f (fun (x:A) => Z.min (g1 x) (g2 x)).
Proof.
  intros D1 D2.
  forwards (c1 & c1_pos & U1): dominated_nonneg_const D1.
  forwards (c2 & c2_pos & U2): dominated_nonneg_const D2.
  exists (Z.max c1 c2).
  revert U1 U2; filter_closed_under_intersection.
  introv (? & ?). math_nia.
Qed.

Lemma dominated_min_distr_nary domain N f g1 g2 :
  dominated (nFilterType domain N) (Uncurry f) (Uncurry g1) ->
  dominated (nFilterType domain N) (Uncurry f) (Uncurry g2) ->
  dominated (nFilterType domain N)
    (Uncurry f)
    (Fun' (fun p => Z.min (Generic.App g1 p) (Generic.App g2 p))).
Proof. prove_nary dominated_min_distr. Qed.

Lemma dominated_sqrt_up A f g :
  ultimately A (fun (x:A) => 0 <= g x) ->
  dominated A f g ->
  dominated A (fun (x:A) => Z.sqrt_up (f x)) (fun (x:A) => Z.sqrt_up (g x)).
Proof.
  intros P D.
  forwards (c & c_pos & U): dominated_nonneg_const D.
  exists (Z.sqrt_up c).
  revert P U; filter_closed_under_intersection.
  introv (Hg & H).
  rewrite (Z.abs_eq (g a)) // in H.
  rewrite !(Z.abs_eq (Z.sqrt_up _)); try apply Z.sqrt_up_nonneg.
  tests: (0 <= f a).
  { rewrite (Z.abs_eq (f a)) // in H.
    rewrite (Z.sqrt_up_le_mono _ _ H). apply~ Z.sqrt_up_mul_above. }
  { rewrite Z.sqrt_up_eqn0. math. eauto using Z.sqrt_up_nonneg with zarith. }
Qed.

Lemma dominated_sqrt_up_nary domain N f g :
  ultimately (nFilterType domain N) (Fun' (fun p => 0 <= Generic.App g p)) ->
  dominated (nFilterType domain N) (Uncurry f) (Uncurry g) ->
  dominated (nFilterType domain N)
    (Fun' (fun p => Z.sqrt_up (Generic.App f p)))
    (Fun' (fun p => Z.sqrt_up (Generic.App g p))).
Proof. prove_nary dominated_sqrt_up. Qed.

Lemma ψ_dominated :
  dominated
    (product_filterType Z_filterType Z_filterType)
    (fun '(m, n) => ψ m n)
    (fun '(m, n) => m * Z.min (Z.sqrt_up m) (Int_part (power_two_third (IZR n)))).
Proof.
  unfold ψ. dominated.
  apply_nary dominated_sum_distr_nary.
  { unfold potential_max, level_upper_bound. dominated.
    apply_nary dominated_sum_distr_nary.
    { apply_nary dominated_min_nary.
      { apply filter_universe_alt. intros [? ?]. apply Z.sqrt_up_nonneg. }
      { apply filter_universe_alt. intros [? ?]. admit. }
      { apply filter_universe_alt. intros [? ?]. apply Z.sqrt_up_nonneg. }
      { apply filter_universe_alt. intros [? ?]. admit. }
      { apply_nary dominated_sqrt_up_nary.
        { apply ultimately_lift1. ultimately_greater. }
        { dominated. } }
      { admit. (* TODO *) } }
    { apply_nary dominated_min_distr_nary.
      { apply_nary dominated_cst_limit_nary. apply limit_lift1.
        (* TODO: lemma *)
        rewrite limitPZ. intros y. rewrite ZP.
        tests: (0 <= y).
        { exists (y * y). intros n Hn.
          rewrite -(Z.sqrt_up_le_mono (y * y)) //.
          rewrite Z.sqrt_up_square //. }
        { exists 0. intros. rewrite -Z.sqrt_up_nonneg //. } }
      { apply_nary dominated_cst_limit_nary. apply limit_lift2.
        (* TODO: lemma *)
        rewrite limitPZ. intros y. rewrite ZP.
        (* TODO *) admit. } } }
  { eapply dominated_transitive with (fun '(t, _) => t * 1). now dominated.
    apply_nary dominated_mul_nary. apply dominated_reflexive.
    (* TODO: lemma: same as before *) admit. }
Qed.

End Simple_sparse.
