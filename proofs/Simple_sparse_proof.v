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

Lemma check_path_spec :
  specZ [cost \in_O (fun n => n)] (
    forall g G L M x y,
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
             /\ (forall z, enough_edges_below (G \+> (y, x)) L' z)])).
Proof.
  xspecO_refine straight_line.
  intros. xcf. xopen g. xpull; intros I HInv.
  xpay. xapps~. xif.
  { (* x = y *)
    subst y. xrets. applys~ ϕ_nonneg. apply rtclosure_refl. }
  xapps~. xapps~. xif as CC.
  { (* L x > L y *)
    xrets. splits~.
    { intro. forwards~: Inv_pseudotopo_reachable x y. math. }
    { intro z. forwards~: Inv_edges_below z. } }

  asserts~: (L x <= L y). clear CC.
  xapp~ L as bres. set (Ly := L y). piggybank: *rhs.
  intros M' (HI & Hres). xmatch.
  { (* B_Found *)
    xrets~. applys~ ϕ_nonneg. }
  { (* B_Done *)
    xrets. unpack. splits~.
    intro z. forwards~: Inv_edges_below z. }
  { (* B_Continue *)
    destruct Hres as (Hres1 & Hres2 & Hres3 & Hres4).
    xapp~ as fres.
    { branches; math. }
    { unfold ϕ. rewrite Z.mul_add_distr_l, credits_split_eq.
      hsimpl. piggybank: *rhs. }
    intros L' I' (HL'x & HL'). xmatch.
    { (* F_FoundPath *)
      xpull. intros (t&Ht1&Ht2). xrets.
      applys~ (>> rtclosure_trans t). applys~ Hres3. }
    { (* F_Done *)
      xpull. intros (Rnomark & HI' & Henough). xrets.
      { unfold ϕ. rewrite Z.mul_add_distr_l, credits_split_eq. hsimpl. }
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

  cleanup_cost. monotonic. dominated.
Qed.

Hint Extern 1 (RegisterSpec check_path) =>
  Provide check_path_spec.

Lemma add_edge_nodes_spec :
  forall g G L M v w,
  v \in nodes G ->
  w \in nodes G ->
  app add_edge_nodes [g v w]
    PRE (g ~> Graph G L M)
    POST (fun (res: add_edge_result_) =>
      match res with
      | Ok => Hexists L' M',
        g ~> Graph (G \+> (v, w)) L' M'
      | Cycle => Hexists L' M' I',
        g ~> GraphImpl G L' M' I' \*
        \[ reachable (has_edge G) w v ]
      end).
Proof.
  introv Hv Hw. xcf.
  xopen g. xpull;=> I HInv. xapps_spec~ check_edge_spec. xclose~ g.
  xif. xret.
  (* The edge is already in the graph *)
  { rewrite add_edge_redundant; autos~. hsimpl~. }
  xapp~ as has_path. intros M' I' L'. destruct has_path.
  { (* Cycle *)
    xpull;=> Hpath. xif. xrets~. }
  { (* Ok *)
    xpull;=> (Hnopath & HLxy & HI0 & Henough). xif.
    xapp_spec~ unsafe_add_edge_spec. xclose~ g.
    applys~ Inv_add_edge. xrets~. }
Qed.

End Simple_sparse.
