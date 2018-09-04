Set Implicit Arguments.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation LibTactics.
Require Import TLCBuffer LibRelationExtra CFIteration LibTacticsExtra.

Require Import GraphModel GraphImpl.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

Ltac auto_tilde ::= eauto with graph maths.

(******************************************************************************)

Definition incoming_level G L : binary node :=
  fun x y => has_edge G y x /\ L y = L x.

Hint Unfold incoming_level : rel_crush.

Definition outgoing_level G L : binary node :=
  fun x y => has_edge G x y /\ L y = L x.

Hint Unfold outgoing_level : rel_crush.

(******************************************************************************)

Notation reachable := rtclosure.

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

Lemma reachable_incoming_level : forall G L x y,
  reachable (incoming_level G L) x y ->
  L x = L y.
Proof.
  introv. pose ltac_mark; induction 1 using rtclosure_ind_l; gen_until_mark.
  - auto.
  - intros y x z Exy Ryz Lyz. unfold incoming_level in Exy. math.
Qed.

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

Lemma exploit_reachable_incoming_level : forall G L v x,
  reachable (incoming_level G L) v x ->
  L x = L v /\ reachable (has_edge G) x v.
Proof.
  introv HR.
  splits. now forwards~: reachable_incoming_level.
  applys covariant_rtclosure; cycle 1.
  now apply use_path_reverse, HR. rel_crush.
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

(******************************************************************************)

Definition mkedges x ys :=
  LibList.map (fun y => (x, y)) ys.

Lemma mkedges_suffix : forall x ys ys',
  suffix ys ys' ->
  suffix (mkedges x ys) (mkedges x ys').
Proof.
  introv (zs & Hzs).
  exists (mkedges x zs). unfold mkedges. rewrite <-Hzs.
  rew_listx~.
Qed.

Hint Resolve mkedges_suffix.
