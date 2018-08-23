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
Require Import Entry GraphModel GraphImpl GraphInv Graph Paths.

Require Import Backward_traversal_proof.
Require Import Forward_traversal_proof.

Open Scope set_scope.
Open Scope graph_scope.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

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
    forwards~: Hind. applys~ rtclosure_l. unfolds~. }
Qed.

Hint Resolve Inv_pseudotopo.

Lemma exists_path_spec : forall g G L M E x y,
  x \in nodes G ->
  y \in nodes G ->
  app exists_path [g x y]
    PRE (g ~> Graph G L M E)
    POST (fun (b:bool) =>
      if b then
        Hexists M' I' L', g ~> GraphImpl G L' M' I' E \*
        \[ reachable (has_edge G) x y ]
      else
        Hexists M' L', g ~> Graph G L' M' E \*
        \[ ~ reachable (has_edge G) x y ]).
Proof.
  intros. xcf. xopen g. xpull; intros I HInv.
  xapps~. xif.
  { (* x = y *)
    subst y. xrets. apply rtclosure_refl. }
  xapps~. xapps~. xif as CC.
  { (* L x > L y *)
    xclose~ g. xrets. intro.
    forwards~: Inv_pseudotopo_reachable x y. math. }

  asserts~: (L x <= L y). clear CC.
  xclose~ g. xapp~ L as bres. intros M' Hres. xmatch.
  { (* B_Found *)
    xret. xopen g. hsimpl~. }
  { (* B_Done *)
    xrets. unpack. assumption. }
  { (* B_Continue *)
    destruct Hres as (Hres1 & Hres2 & Hres3 & Hres4).
    xapp~ as fres. { branches; math. }
    xmatch.
    { (* F_FoundPath *)
      xpull. intros (t&Ht1&Ht2) L' I'. xrets.
      applys~ (>> rtclosure_trans t). applys~ Hres3. }
    { (* F_Done *)
      xpull. intros Rnomark L'. xrets. intro Rxy.
      destruct Hres4 as [(Lxy & Ly & RLy) | Ly].
      { forwards~ (z1&z2&?): path_crossing_edge x y.
        unpack. forwards~: Rnomark z2.
        { applys (>> rtclosure_r z1); [| now unfolds~].
          applys~ reachable_edge_to_upd_below. } }
      { forwards~: Rnomark y. applys~ reachable_edge_to_upd_below. } } }
Qed.

Hint Extern 1 (RegisterSpec exists_path) =>
  Provide exists_path_spec.
