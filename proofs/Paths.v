Set Implicit Arguments.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation LibTactics.
Require Import TLCBuffer LibRelationExtra CFIteration LibTacticsExtra.

Require Import GraphModel GraphImpl GraphInv.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

Ltac auto_tilde ::= eauto with graph maths.

(******************************************************************************)

Definition src_marked M (m: mark) : binary node :=
  fun x y => M x = m.

Definition marked M (m: mark) : binary node :=
  fun x y => M x = m /\ M y = m.

Hint Unfold src_marked marked : rel_crush.

Lemma marked_fupdate_covariant : forall M m x,
  rel_incl (marked M m) (marked (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, marked. intros. rewrite !fupdate_eq.
  unpack. repeat case_if~.
Qed.

Lemma src_marked_fupdate_covariant : forall M m x,
  rel_incl (src_marked M m) (src_marked (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, src_marked. intros. rewrite !fupdate_eq.
  unpack. repeat case_if~.
Qed.

Lemma reachable_marked_of_src_marked : forall M m x y,
  reachable (src_marked M m) x y ->
  M y = m ->
  reachable (marked M m) x y.
Proof.
  introv H Hy.
  applys rtclosure_ind_r
        (src_marked M m)
        (fun x y => M y = m -> reachable (marked M m) x y); auto.
  { intros. apply rtclosure_refl. }
  { intros y' x' z' ? Hpath Hedge ?. unfold src_marked in Hedge.
    specializes~ Hpath. applys~ rtclosure_r y'. unfolds~ marked. }
Qed.

(******************************************************************************)

Definition incoming_marked G L M m : binary node :=
  inter (incoming_level G L) (marked M m).

Definition incoming_src_marked G L M m : binary node :=
  inter (incoming_level G L) (src_marked M m).

Hint Unfold incoming_marked incoming_src_marked : rel_crush.

Lemma incoming_marked_fupdate_covariant : forall G L M m x,
  rel_incl (incoming_marked G L M m) (incoming_marked G L (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, incoming_marked, inter. intros; unpack.
  splits~. applys~ marked_fupdate_covariant.
Qed.

Lemma incoming_src_marked_fupdate_covariant : forall G L M m x,
  rel_incl (incoming_src_marked G L M m) (incoming_src_marked G L (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, incoming_src_marked, inter. intros; unpack.
  splits~. applys~ src_marked_fupdate_covariant.
Qed.

Lemma reachable_incoming_marked_of_incoming_src_marked : forall G L M m x y,
  reachable (incoming_src_marked G L M m) x y ->
  M y = m ->
  reachable (incoming_marked G L M m) x y.
Proof.
  introv. pose ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
  - intros. apply rtclosure_refl.
  - intros y x z Rxy Eyz Ind Mz.
    unfold incoming_src_marked, inter, src_marked in Eyz. unpack.
    applys~ rtclosure_r y. unfolds~ incoming_marked, inter, marked.
Qed.

Lemma reachable_incoming_level : forall G L x y,
  reachable (incoming_level G L) x y ->
  L x = L y.
Proof.
  introv. pose ltac_mark; induction 1 using rtclosure_ind_l; gen_until_mark.
  - auto.
  - intros y x z Exy Ryz Lyz. unfold incoming_level in Exy. math.
Qed.

Hint Resolve
     incoming_marked_fupdate_covariant
     incoming_src_marked_fupdate_covariant.

Lemma incoming_level_of_mem_incoming_level : forall G L ys x y,
  to_set ys = incoming_level G L x -> mem y ys -> incoming_level G L x y.
Proof.
  introv HI M. rewrite mem_to_set, HI in M.
  apply M. (* sketchy *)
Qed.

Hint Resolve incoming_level_of_mem_incoming_level.

Lemma has_edge_of_incoming_level : forall G L x y,
  incoming_level G L x y -> has_edge G y x.
Proof.
  unfold incoming_level. tauto.
Qed.

Hint Resolve has_edge_of_incoming_level.

Lemma reachable_same_level : forall G L I E x y,
  Inv G L I E ->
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
    applys~ rtclosure_l y. unfolds~ incoming_level. }
Qed.

Lemma exploit_reachable_incoming_src_marked : forall G L M m v x,
  M x = m ->
  reachable (incoming_src_marked G L M m) v x ->
  L x = L v /\ reachable (has_edge G) x v.
Proof.
  introv Hmarked HR.
  apply reachable_incoming_marked_of_incoming_src_marked in HR; autos~.
  splits.
  { symmetry. applys reachable_incoming_level G.
    applys~ covariant_rtclosure. rel_crush. }
  { apply use_path_reverse. applys~ covariant_rtclosure. rel_crush. }
Qed.

Lemma has_edge_of_mem_outgoing : forall G ys x y,
  to_set ys = out_edges G x -> mem y ys -> has_edge G x y.
Proof.
  introv H ?. rewrite <-out_edges_has_edge. rewrite~ <-H.
Qed.

Hint Resolve has_edge_of_mem_outgoing.

Lemma mem_of_has_edge : forall G ys x y,
  to_set ys = out_edges G x -> has_edge G x y -> mem y ys.
Proof.
  introv H ?. rewrite <-out_edges_has_edge in *. rewrites~ <-H in *.
Qed.

Hint Resolve mem_of_has_edge.
