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
  intros. xcf. xopen g. xpull; intros I ?.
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
    destruct Hres as (Hres1 & Hres2 & Hres3).
    xapp~ as fres. { branches; math. }
    xmatch.
    { (* F_FoundPath *)
      xpull. intros (t&Ht1&Ht2) L' I'. xrets.
      applys~ (>> rtclosure_trans t). applys~ Hres2. }
    { (* F_Done *)
      xpull; intros L'. xrets.
      admit. (* TODO *) } }
Qed.

Hint Extern 1 (RegisterSpec exists_path) =>
  Provide exists_path_spec.
