Set Implicit Arguments.

From Coq Require Import Reals.
From Coq.micromega Require Import Lra Lia.

From TLC Require Import LibInt LibRelation LibSet LibMap LibLogic LibTactics
                        LibEpsilon LibWf LibFun LibIntTactics.
Require Import MathLemmas.
Require Import ssreflect.
Require Import TLCBuffer.
Require Import LibRelationExtra.
Require Import GraphModel Paths.

Require Import GraphImpl.

Open Scope graph_scope.
Open Scope Z_scope.

Ltac auto_tilde ::= eauto with maths graph.

Close Scope boolean_if_scope.
Open Scope general_if_scope.

(******************************************************************************)
(* Functional invariants *)

Section GraphInv.

Context `{GM: GraphModel node}.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

Definition levels_pseudotopo G L :=
  forall x y,
    has_edge G x y ->
    L x <= L y.

Definition enough_edges_below G L x :=
  L x > 1 ->
  L x - 1 <= card (coacc_edges_at_level G L (L x - 1) x).

Record Inv0 G L I : Prop := {
  Inv_acyclic :
    acyclic G;
  Inv_pseudotopo :
    levels_pseudotopo G L;
  Inv_levels :
    forall x, 1 <= L x;
  Inv_levels_outside_graph :
    forall x, x \notin nodes G -> L x = 1;
  Inv_incoming :
    I = incoming_level G L;
}.

Record Inv G L I : Prop := {
  Inv_Inv0 :
    Inv0 G L I;
  Inv_edges_below x :
    enough_edges_below G L x;
}.

Hint Resolve Inv_Inv0.

Lemma Inv_incoming_extens : forall G L I x y,
  Inv G L I ->
  y \in I x ->
  incoming_level G L x y.
Proof.
  intros. rewrites~ <-(>> Inv_incoming).
Qed.

Lemma Inv_incoming_in_dom : forall G L I x,
  Inv G L I ->
  foreach (fun y => y \in nodes G) (I x).
Proof.
  introv HInv. intros y Hy.
  rewrites~ (>>Inv_incoming) in Hy.
  forwards: edges_in_nodes y x;
  repeat (match goal with H: _ |- _ => eapply H end; eauto).
Qed.

Lemma pseudotopo_reachable : forall G L x y,
  levels_pseudotopo G L ->
  reachable (has_edge G) x y ->
  L x <= L y.
Proof.
  introv LP R. intros.
  applys~ rtclosure_ind_l (has_edge G) (fun x y => L x <= L y).
  introv He. forwards~: LP.
Qed.

Lemma Inv_pseudotopo_reachable : forall G L I x y,
  Inv G L I ->
  reachable (has_edge G) x y ->
  L x <= L y.
Proof.
  intros. forwards~: pseudotopo_reachable. applys~ Inv_pseudotopo.
Qed.

Lemma Inv_reachable_same_level : forall G L I x y,
  Inv G L I ->
  reachable (has_edge G) x y ->
  L x = L y ->
  reachable (incoming_level G L) y x.
Proof.
  introv HInv H. apply prove_path_reverse in H. revert x y H.
  lets: ltac_mark. induction 1 using rtclosure_ind_l; gen_until_mark.
  { intros. apply rtclosure_refl. }
  { intros y x z Hedge_xy Hreachable_yz Hreachable_yz_level Hlevel_xz.
    assert (L y = L x).
    { forwards~: Inv_pseudotopo Hedge_xy.
      rewrite <-rtclosure_reverse in Hreachable_yz.
      forwards~: Inv_pseudotopo_reachable Hreachable_yz. }
    applys~ rtclosure_l y. unfold incoming_level. splits~. }
Qed.

Lemma edges_at_level_add_edge_incl : forall G L l x y,
  x \in nodes G ->
  y \in nodes G ->
  edges_at_level G L l \c edges_at_level (G \+> (x, y)) L l.
Proof.
  introv Hx Hy. unfold edges_at_level. rew_set. intros [u v]. rew_set.
  intros (? & ? & ?). splits~.
Qed.

Lemma coacc_edges_add_edge_incl : forall G z x y,
  x \in nodes G ->
  y \in nodes G ->
  coacc_edges G z \c coacc_edges (G \+> (x, y)) z.
Proof.
  introv Hx Hy. rew_set. intros [u v]. unfold coacc_edges. rew_set.
  intros (Huv & HR). splits~. applys~ covariant_rtclosure.
Qed.

Lemma coacc_edges_reachable : forall G x y,
  reachable (has_edge G) x y ->
  coacc_edges G x \c coacc_edges G y.
Proof.
  introv HR. rew_set. intros [u v]. unfold coacc_edges. rew_set.
  intros (?&?). splits~. applys~ rtclosure_trans.
Qed.

Lemma coacc_edges_at_level_new_levels : forall G L L' l y,
  (forall x,
     reachable (has_edge G) x y ->
     L x = l ->
     L' x = L x) ->
  coacc_edges_at_level G L l y \c coacc_edges_at_level G L' l y.
Proof.
  introv H.
  unfold coacc_edges_at_level. rew_set. intros [u v].
  unfold edges_at_level, coacc_edges. rew_set.
  intros; unpack. splits~. split~.
  rewrite~ (H u). rewrite~ (H v). apply~ (>>rtclosure_l v).
Qed.

Lemma enough_edges_below_add_edge1 : forall G L x y z,
  x \in nodes G ->
  y \in nodes G ->
  enough_edges_below G L z ->
  enough_edges_below (G \+> (y, x)) L z.
Proof.
  introv Hx Hy H. intros Hz. specializes H Hz.
  transitivity (card (coacc_edges_at_level G L (L z - 1) z)); auto.
  apply~ card_le_of_incl'.
  unfold coacc_edges_at_level.
  forwards~: edges_at_level_add_edge_incl G L (L z - 1) y x.
  forwards~: coacc_edges_add_edge_incl G z y x.
  set_prove.
Qed.

Hint Resolve enough_edges_below_add_edge1.

Lemma enough_edges_below_reachable : forall G L x y,
  enough_edges_below G L x ->
  reachable (has_edge G) x y ->
  L x = L y ->
  enough_edges_below G L y.
Proof.
  introv Hx Hxy HLxy.
  intros HLy. specializes Hx __. math.
  transitivity (card (coacc_edges_at_level G L (L x - 1) x)); autos~.
  apply~ card_le_of_incl'. rewrite HLxy. unfold coacc_edges_at_level.
  forwards~: coacc_edges_reachable x y.
  set_prove.
Qed.

Lemma enough_edges_below_add_edge2 : forall G L x y,
  x \in nodes G ->
  y \in nodes G ->
  enough_edges_below G L x ->
  L x = L y ->
  enough_edges_below (G \+> (x, y)) L y.
Proof.
  introv ? ? Hx HLxy.
  applys~ enough_edges_below_reachable. applys~ rtclosure_once.
Qed.

Lemma enough_edges_below_add_edge3 : forall G L x y,
  x \in nodes G ->
  y \in nodes G ->
  L x <= card (coacc_edges_at_level G L (L x) x) ->
  L y = L x + 1 ->
  enough_edges_below (G \+> (x, y)) L y.
Proof.
  introv ? ? HLx HEx HLy.
  rewrite HEx. ring_simplify. transitivity (card (coacc_edges_at_level G L (L x) x)); autos~.
  apply~ card_le_of_incl'. unfold coacc_edges_at_level.
  forwards~: edges_at_level_add_edge_incl G L (L x) x y.
  forwards~: coacc_edges_add_edge_incl G x x y.
  forwards~: coacc_edges_reachable (G \+> (x, y)) x y. now apply~ rtclosure_once.
  set_prove.
Qed.

Lemma Inv_add_edge : forall G L I x y,
  x \in nodes G ->
  y \in nodes G ->
  Inv0 G L I ->
  ~ reachable (has_edge G) y x ->
  L x <= L y ->
  (forall z, enough_edges_below (G \+> (x, y)) L z) ->
  Inv (G \+> (x, y)) L (If L x = L y then fupdate_add I y x else I).
Proof.
  introv Hx Hy HInv Hpath HLxy Henough.
  constructor; [constructor|]; try (solve [ autos | apply HInv ]).
  { applys~ acyclic_add_edge. apply HInv. }
  { unfold levels_pseudotopo. intros x' y' Hx'y'.
    rewrite~ has_edge_add_edge in Hx'y'. branches; [now apply~ HInv|].
    unpack; substs~. }
  { intros z Hz. rewrite nodes_add_edge in Hz. applys~ HInv. }
  { (* blerg *)
    assert (HEQ: forall (X Y: node -> set node), (forall x y, X x y <-> Y x y) -> X = Y).
    { introv HH. apply LibEqual.fun_ext_1. intro. rew_set. apply HH. }
    assert (HIL: forall G L x y, y \in (incoming_level G L x:set node) = incoming_level G L x y).
    { intros. reflexivity. }

   rewrites~ (>> Inv_incoming HInv).
   case_if.
   { apply LibEqual.fun_ext_1. intro x'. rew_set. intro y'.
     unfold fupdate_add. fupdate_case.
     { subst x'. rew_set. rewrite !HIL. unfold incoming_level.
       rewrite~ has_edge_add_edge. (* tauto ? *)
       split; intro; repeat first [ branches~ | progress unpack | substs~ ]. }
     { rewrite !HIL. unfold incoming_level. rewrite~ has_edge_add_edge.
       split; intro; repeat first [ branches~ | progress unpack | substs~ ]. false~. } }
   { apply HEQ. intros x' y'. unfold incoming_level. rewrite~ has_edge_add_edge.
     split; intro; repeat first [ branches~ | progress unpack | substs~ ]. false~. } }
Qed.

Lemma Inv_card_edges_lower_bound_rec :
  forall G L I k,
  Inv G L I ->
  (exists x, L x = k) ->
  ((IZR k-1)² / 2 <=
   IZR (card (set_st (fun '(x, y) => has_edge G x y /\ L x < k /\ L y < k)%Z)))%R.
Proof.
  introv INV. induction_wf IH: (downto 1) k. introv [x <-].
  forwards~ [HLx%Z.lt_gt|<-]%Zle_lt_or_eq : Inv_levels x; cycle 1.
  { apply (Rle_trans _ 0%R). unfold Rsqr. lra. apply IZR_le. math. }
  forwards~ Hcard : Inv_edges_below x HLx.
  forwards IH' : IH (L x - 1); [math| |].
  { assert (exists e, e \in coacc_edges_at_level G L (L x - 1) x)
      as [[a b] [[?[??]]?]]; [|now eauto].
    apply exists_of_not_forall. contradict Hcard.
    rewrite (is_empty_prove (coacc_edges_at_level _ _ _ _)) // card_empty.
    math. }
  forwards Hcard' : Rplus_le_compat.
  { apply IZR_le, Hcard. } { apply IH'. }
  rewrite <-plus_IZR, <-plus_nat_eq_plus_int, <-card_disjoint_union in Hcard'; cycle 1.
  { auto. }
  { eapply finite_incl, (finite_graph_edges G). apply incl_prove.
    intros [u v]. rewrite in_set_st_eq. tauto. }
  { apply disjoint_prove. intros [u v] [[_ [? _]] _]. rewrite in_set_st_eq. math. }
  eapply Rle_trans; [|eapply Rle_trans; [apply Hcard'|]].
  { rewrite minus_IZR. unfold Rsqr. lra. }
  apply IZR_le, card_le_of_incl'.
  { eapply finite_incl, (finite_graph_edges G). apply incl_prove.
    intros [u v]. rewrite in_set_st_eq. tauto. }
  apply incl_prove. intros [u v].
  unfold coacc_edges_at_level, edges_at_level, coacc_edges.
  rewrite set_in_union_eq set_in_inter_eq !in_set_st_eq. now intuition math.
Qed.

Lemma Inv_card_edges_lower_bound : forall G L I k,
  Inv G L I ->
  (exists x, L x = k) ->
  ((IZR k-1)² / 2 <= IZR (card (edges G)))%R.
Proof.
  introv INV Hk. eapply Rle_trans. eapply Inv_card_edges_lower_bound_rec; now eauto.
  apply IZR_le, card_le_of_incl'; [now apply finite_graph_edges|].
  apply incl_prove. intros [u v]. rewrite in_set_st_eq. intuition.
Qed.

Lemma Inv_level_upper_bound_edges : forall G L I k,
  Inv G L I ->
  (exists x, L x = k) ->
  k <= Z.sqrt_up (2 * card (edges G)) + 1.
Proof.
  introv INV Hk. apply Z.le_sub_le_add_r, Z.square_le_simpl_nonneg.
  { apply Z.sqrt_up_nonneg. }
  etransitivity; [|now apply Z.sqrt_sqrt_up_spec; math].
  apply le_IZR. rewrite !mult_IZR minus_IZR.
  forwards Hle : Inv_card_edges_lower_bound G L I k; [now auto..|].
  unfold Rsqr in Hle. lra.
Qed.

Lemma Inv_card_nodes_lower_bound_rec : forall G L I k,
  Inv G L I ->
  (exists x, L x = k) ->
  (2/3 * (IZR k-1) * sqrt (IZR k-1) <=
     IZR (card (set_st (fun x => x \in nodes G /\ L x < k)%Z)))%R.
Proof.
  introv INV. induction_wf IH: (downto 1) k. introv [x <-].
  forwards~ [HLx%Z.lt_gt|HLx]%Zle_lt_or_eq : Inv_levels x; cycle 1.
  { rewrite <- HLx. ring_simplify. apply IZR_le. math. }
  forwards~ Hcard_edges : Inv_edges_below x HLx.
  forwards IH' : IH (L x - 1); [math| |].
  { assert (exists e, e \in coacc_edges_at_level G L (L x - 1) x)
      as [[a b] [[?[??]]?]]; [|now eauto].
    apply exists_of_not_forall. contradict Hcard_edges.
    rewrite (is_empty_prove (coacc_edges_at_level _ _ _ _)) // card_empty.
    math. }
  assert (HcardLx : (sqrt (IZR (L x) - 1) <=
            IZR (card (set_st (fun y => y \in nodes G /\ L y = L x - 1)%Z)))%R).
  { apply Rsqr_incr_0_var; [|apply IZR_le; math].
    rewrite <-minus_IZR, Rsqr_sqrt; [|apply IZR_le; math].
    unfold Rsqr. rewrite <-mult_IZR. apply IZR_le.
    etransitivity; [now apply Hcard_edges|].
    assert (LibSet.finite (set_st (fun y : node => y \in nodes G /\ L y = (L x - 1)%I))).
    { eapply finite_incl, (finite_graph G). apply incl_prove.
      intros u. rewrite in_set_st_eq. tauto. }
    rewrite <-Nat2Z.inj_mul, <-card_prod; [|now auto..].
    apply inj_le, card_le_of_incl. now auto using finite_prod.
    apply incl_prove. intros [u v]. unfold coacc_edges_at_level, edges_at_level.
    rewrite in_inter_eq in_prod_eq !in_set_st_eq. intros [(Huv & -> & ->) _].
    repeat splits~. apply~ has_edge_in_nodes_l. apply~ has_edge_in_nodes_r. }
  forwards Hcard' : Rplus_le_compat.
  { apply HcardLx. } { apply IH'. }
  rewrite <-plus_IZR, <-plus_nat_eq_plus_int, <-card_disjoint_union in Hcard'; cycle 1.
  { eapply finite_incl, (finite_graph G). apply incl_prove.
    intros u. rewrite in_set_st_eq. tauto. }
  { eapply finite_incl, (finite_graph G). apply incl_prove.
    intros u. rewrite in_set_st_eq. tauto. }
  { apply disjoint_prove. intros u. rewrite !in_set_st_eq. math. }
  eapply Rle_trans; [|eapply Rle_trans; [apply Hcard'|]]; cycle 1.
  { apply IZR_le, card_le_of_incl'.
    - eapply finite_incl, (finite_graph G). apply incl_prove.
      intros u. rewrite in_set_st_eq. tauto.
    - apply incl_prove. intros u. rewrite in_union_eq !in_set_st_eq.
      clear. now intuition math. }
  clear -HLx. rewrite minus_IZR. apply Z.gt_lt, Zlt_le_succ, IZR_le in HLx. simpl in HLx.
  replace (IZR (L x) - 1 - 1)%R with (IZR (L x) - 2)%R by lra.
  assert (2 * (IZR (L x) - 2) * (sqrt (IZR (L x) - 1) - sqrt (IZR (L x) - 2)) <=
          sqrt (IZR (L x) - 1))%R; [|lra].
  assert (0 < sqrt (IZR (L x) - 1) + sqrt (IZR (L x) - 2))%R as Hdemompos.
  { rewrite <-(Rplus_0_r 0). apply Rplus_lt_le_compat, sqrt_pos.
    apply sqrt_lt_R0. lra. }
  replace (sqrt (IZR (L x) - 1) - sqrt (IZR (L x) - 2))%R
    with (/(sqrt (IZR (L x) - 1) + sqrt (IZR (L x) - 2)))%R; cycle 1.
  { eapply Rmult_eq_reg_r; [rewrite -> Rinv_l; [|lra]|lra].
    rewrite Rsqr_minus_plus !Rsqr_sqrt; lra. }
  eapply Rmult_le_reg_r; [apply Hdemompos|]. rewrite Rmult_assoc ?Rinv_l; [lra|].
  rewrite Rmult_plus_distr_l sqrt_def; [lra|].
  eapply Rle_trans, Rplus_le_compat_l, Rmult_le_compat_r, sqrt_le_1_alt.
  - rewrite -> sqrt_def; lra.
  - apply sqrt_pos.
  - lra.
Qed.

Lemma Inv_card_nodes_lower_bound : forall G L I k,
  Inv G L I ->
  (exists x, L x = k) ->
  (2/3 * (IZR k-1) * sqrt (IZR k-1) <= IZR (card (nodes G)))%R.
Proof.
  introv INV Hk. eapply Rle_trans. eapply Inv_card_nodes_lower_bound_rec; now eauto.
  apply IZR_le, card_le_of_incl'; [now apply finite_graph|].
  apply incl_prove. intros u. rewrite in_set_st_eq. intuition.
Qed.

(* Coq's Rpower function is undefined when its first parameter is 0. *)
Definition power_two_third (x : R) : R :=
  if Rle_dec x 0 then 0%R else Rpower x (2/3).

Lemma power_two_third_nonneg r :
  (r <= 0 \/ 1 <= r)%R ->
  (0 <= power_two_third r)%R.
Proof.
  intros Hr.
  unfold power_two_third. case_if; [lra|].
  assert (Rpower r 0 <= Rpower r (2/3))%R as Hpow.
  { apply Rle_Rpower; lra. }
  rewrite Rpower_O in Hpow; lra.
Qed.

Lemma Inv_level_upper_bound_nodes : forall G L I k,
  Inv G L I ->
  (exists x, L x = k) ->
  k <= Int_part (power_two_third (3/2 * IZR (card (nodes G)))) + 1.
Proof.
  introv INV Hk.
  assert (IZR k <= power_two_third (3 / 2 * IZR (card (nodes G))) + 1)%R
    as Hbound; cycle 1.
  { eapply Zlt_succ_le, lt_IZR, Rle_lt_trans.
    - apply Hbound.
    - rewrite succ_IZR plus_IZR.
      match goal with
      | |- context [Int_part ?X] => destruct (base_Int_part X) as [_ ?]; lra
      end. }
  forwards Hbound : Inv_card_nodes_lower_bound G L I k; [now auto..|].
  assert (1 <= IZR k)%R as Hk1.
  { apply IZR_le. destruct Hk as [x <-]. eauto using Inv_levels. }
  unfold power_two_third. destruct Rle_dec as [?|?%Rnot_le_lt].
  - assert ((IZR k - 1) <= 0 \/ sqrt (IZR k - 1) <= 0)%R as [?|Hbound'] by nra; [lra|].
    apply Rsqr_incr_1 in Hbound'; [|apply sqrt_pos|lra].
    rewrite Rsqr_0 Rsqr_sqrt in Hbound'; lra.
  - destruct (Rlt_dec 1 (IZR k)); cycle 1.
    { unfold Rpower.
      match goal with | |- context [exp ?X] => forwards : exp_pos X end; lra. }
    replace (IZR k) with (IZR k - 1 + 1)%R by lra. apply Rplus_le_compat_r.
    rewrite <-(Rpower_1 (IZR k - 1)); [|lra].
    replace 1%R with ((1+/2) * (2/3))%R at 2 by lra.
    rewrite <-Rpower_mult. apply Rle_Rpower_l; [lra|]. split; [apply exp_pos|].
    rewrite Rpower_plus Rpower_1 ?Rpower_sqrt; lra.
Qed.

Definition level_upper_bound (m n : Z) :=
  Z.min
    (Z.sqrt_up (2 * m))
    (Int_part (power_two_third (3/2 * IZR n)))
  + 1.

(* Definition graph_level_upper_bound G : Z := *)
(*   level_upper_bound (card (edges G)) (card (nodes G)). *)

Lemma Inv_level_upper_bound : forall G L I k,
  Inv G L I ->
  (exists x, L x = k) ->
  k <= level_upper_bound (card (edges G)) (card (nodes G)).
Proof.
  introv ??. unfold level_upper_bound. rewrite <-Z.add_min_distr_r.
  eauto 10 using Z.min_glb, Inv_level_upper_bound_edges, Inv_level_upper_bound_nodes.
Qed.

Definition potential_max (m n : Z) :=
  m * level_upper_bound m n.

Definition graph_potential_max G : Z :=
  potential_max (card (edges G)) (card (nodes G)).

Definition Zplus_monoid :=
  LibMonoid.monoid_make Zplus 0.

Instance Zplus_Monoid : LibMonoid.Monoid Zplus_monoid.
Proof.
  unfold Zplus_monoid. constructor; unfolds; math.
Qed.

Instance Zplus_Comm_monoid : LibMonoid.Comm_monoid Zplus_monoid.
Proof.
  constructor. apply Zplus_Monoid. unfold Zplus_monoid. unfolds; math.
Qed.

Definition anti_potential G L : Z :=
  fold Zplus_monoid (fun '(u, v) => L u) (edges G).

Definition potential G L : Z :=
  graph_potential_max G - anti_potential G L.

Lemma Inv_potential_pos : forall G L I,
  Inv G L I ->
  0 <= potential G L.
Proof.
  intros. unfold potential, anti_potential, graph_potential_max, potential_max.
  rewrite {1}fold_eq_fold_to_list {1}card_eq_length_to_list;
    [apply finite_graph_edges|].
  apply Zle_minus_le_0.
  assert (Hlst : forall u v, LibList.mem (u, v) (to_list (edges G)) -> u \in nodes G).
  { intros u v.
    forwards [_ He] : list_repr_to_list_of_finite (edges G);
      [now apply finite_graph_edges|].
    now intros [? _]%He%edges_in_nodes. }
  revert Hlst. induction (to_list (edges G)) as [|[u v] lst IH].
  - intros _. rewrite LibList.fold_nil LibList.length_nil. simpl. math.
  - intros Hlst. rewrite LibList.fold_cons LibList.length_cons. simpl.
    rewrite -> Z_of_nat_S, Z.mul_succ_l, Z.add_comm.
    eauto 10 using Inv_level_upper_bound, Zplus_le_compat.
Qed.

Import LibList.

Lemma card_out_edges_as_list : forall G x,
  card (out_edges G x) =
  length (map snd (filter (fun '(u, v) => u = x) (to_list (edges G)))).
Proof.
  intros. apply list_repr_inv_card. split.
  { assert (HH: noduplicates (to_list (edges G))).
    { eapply noduplicates_of_list_repr.
      apply list_repr_to_list_of_finite. apply finite_graph_edges. }
    revert HH. generalize (to_list (edges G)).
    induction 1 as [|[u v] l' HM Hl HI] using noduplicates_ind .
    - rewrite filter_nil map_nil. apply noduplicates_nil.
    - rewrite filter_cons. case_if.
      + subst u. rewrite map_cons. simpl. apply~ noduplicates_cons.
        intros HM'. forwards~ [uv' [H1 H2]]: map_mem. destruct uv' as [u' v'].
        simpl in H2. subst v'. forwards~ [? ?]: mem_filter_inv. simpl in *. subst~.
      + auto. }
  { intro z. split; intro HH.
    { unfold out_edges. rew_set. forwards~ [[u' v'] [H2 ?]]: map_mem HH.
      simpl in *. subst v'. forwards~ [? ->]: mem_filter_inv H2.
      rewrite~ finite_in_iff_mem_to_list. apply finite_graph_edges. }
    { unfold out_edges in HH. rew_set in HH.
      change z with (snd (x, z)). apply mem_map. apply~ mem_filter.
      rewrite~ <-finite_in_iff_mem_to_list. apply finite_graph_edges. } }
Qed.

Lemma anti_potential_bump_level : forall G L x,
  anti_potential G L + card (out_edges G x) = anti_potential G (fupdate L x (L x + 1)).
Proof.
  intros. unfold anti_potential.
  rewrite !fold_eq_fold_to_list card_out_edges_as_list.
  generalize (to_list (edges G)). intro edges. induction edges as [|[u v] edges' IH].
  { rewrite fold_nil length_nil Z.add_0_r. reflexivity. }
  { rewrite fold_cons filter_cons fold_cons. case_if.
    { subst u. rewrite map_cons length_cons.
      fupdate_case. rewrite <-IH. unfold Zplus_monoid, LibMonoid.monoid_oper. math. }
    { fupdate_case. rewrite <-IH. unfold Zplus_monoid, LibMonoid.monoid_oper. math. } }
Qed.

Lemma anti_potential_weaken_level : forall G L x l,
  L x <= l ->
  anti_potential G L <= anti_potential G (fupdate L x l).
Proof.
  introv Hl. unfold anti_potential.
  rewrite !fold_eq_fold_to_list.
  generalize (to_list (edges G)). intro edges. induction edges as [|[u v] edges' IH].
  { rewrite !fold_nil. reflexivity. }
  { rewrite !fold_cons. simpl. fupdate_case. subst. math. }
Qed.

Lemma potential_bump_level : forall G L x,
  potential G L = potential G (fupdate L x (L x + 1)) + card (out_edges G x).
Proof.
  intros. unfold potential. rewrite~ <-anti_potential_bump_level.
Qed.

Lemma potential_weaken_level : forall G L x l,
  L x <= l ->
  potential G (fupdate L x l) <= potential G L.
Proof.
  intros. unfold potential. forwards~: anti_potential_weaken_level G L.
Qed.

Lemma potential_weaken_bump_level : forall G L x l,
  L x < l ->
  potential G (fupdate L x l) + card (out_edges G x) <= potential G L.
Proof.
  intros. rewrite (potential_bump_level G L x). apply Zplus_le_compat_r.
  etransitivity; cycle 1. applys (>>potential_weaken_level x l).
  now fupdate_case. now rewrite fupdate_fupdate_same.
Qed.

(* The difference of potential when moving node [x] from level [l1] to [l2]. *)
Definition deltap G L x l1 l2 :=
  potential G (fupdate L x l1) - potential G (fupdate L x l2).

Lemma deltap_nonneg: forall G L x l1 l2,
  l1 <= l2 ->
  0 <= deltap G L x l1 l2.
Proof.
  intros. unfold deltap. rewrite Z.le_0_sub.
  assert (fupdate L x l2 = fupdate (fupdate L x l1) x l2) as ->.
  { now rewrite fupdate_fupdate_same. }
  apply potential_weaken_level. rewrite~ fupdate_same.
Qed.

Lemma potential_bump_levels: forall G L x l,
  L x < l ->
  potential G L = potential G (fupdate L x l)
                  + card (out_edges G x)
                  + deltap G L x (L x + 1) l.
Proof.
  intros. rewrite (potential_bump_level G L x). unfold deltap. math.
Qed.

Lemma potential_bump_levels_sub: forall G L x l,
  L x < l ->
  potential G (fupdate L x l) = potential G L
                                - card (out_edges G x)
                                - deltap G L x (L x + 1) l.
Proof. intros. forwards~: potential_bump_levels G L x l. Qed.

(******************************************************************************)
(* Variation of [potential_max] when adding an edge/vertex *)

Lemma level_upper_bound_mono_l : forall m m' n,
  m <= m' ->
  level_upper_bound m n <= level_upper_bound m' n.
Proof.
  intros. unfold level_upper_bound.
  forwards~: Z.sqrt_up_le_mono (2 * m) (2 * m'). math_lia.
Qed.

Lemma level_upper_bound_nonneg: forall m n,
  0 <= level_upper_bound m n.
Proof.
  intros. unfold level_upper_bound.
  apply~ Z.add_nonneg_nonneg. apply Z.min_glb.
  now apply Z.sqrt_up_nonneg. apply Int_part_nonneg.
  apply power_two_third_nonneg.
  tests Cn: (n <= 0).
  { left. forwards: IZR_le Cn. lra. }
  { right. assert (Hn1: 1 <= n) by lia.
    forwards: IZR_le Hn1. lra. }
Qed.

Lemma potential_max_mono_l : forall m m' n,
  0 <= m <= m' ->
  potential_max m n <= potential_max m' n.
Proof.
  intros. unfold potential_max.
  forwards~: level_upper_bound_nonneg m n.
  forwards~: level_upper_bound_nonneg m' n.
  forwards~: level_upper_bound_mono_l m m' n.
  math_nia.
Qed.

Lemma delta_potential_max_add_edge : forall m n,
  0 <= m ->
  level_upper_bound m n <= potential_max (m + 1) n - potential_max m n.
Proof.
  intros. unfold potential_max. rewrite Z.mul_add_distr_r Z.mul_1_l.
  forwards~ lub_mono: level_upper_bound_mono_l m (m+1) n. math_nia.
Qed.

Lemma potential_max_nonneg : forall m n,
  0 <= m ->
  0 <= potential_max m n.
Proof.
  intros. rewrite /potential_max -level_upper_bound_nonneg //. math_nia.
Qed.

(******************************************************************************)

 Lemma anti_potential_add_edge : forall G L v w,
  v \in nodes G ->
  w \in nodes G ->
  ~ has_edge G v w ->
  anti_potential (G \+> (v, w)) L = anti_potential G L + L v.
Proof.
  intros. rewrite /anti_potential edges_add_edge //.
  rewrite LibSet.fold_union. apply finite_graph_edges. apply finite_single.
  { rew_set. intros [? ?]. unfold has_edge in *. rew_set. congruence. }
  simpl. rewrite LibSet.fold_single. reflexivity.
Qed.

Lemma delta_potential_add_edge : forall G L v w,
  v \in nodes G ->
  w \in nodes G ->
  ~ has_edge G v w ->
  potential (G \+> (v, w)) L - potential G L =
  graph_potential_max (G \+> (v, w)) - graph_potential_max G - L v.
Proof. intros. rewrite /potential anti_potential_add_edge //. math. Qed.

End GraphInv.

Hint Resolve Inv_Inv0.
Hint Resolve enough_edges_below_add_edge1.
