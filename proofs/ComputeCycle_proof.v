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
Require Import BigO.CFMLBigO.
Require Import HeapTacticsExtra.

Require Import TLCBuffer LibRelationExtra LibTacticsExtra.
Require Import GraphModel RawGraph Paths.
Require Import GraphFunctionalInvariants.

Open Scope set_scope.
Open Scope graph_scope.

Section ComputeCycle.

Context `{GM: GraphModel vertex}.

Implicit Types G : graph vertex.
Implicit Types L : vertex -> int. (* levels *)
Implicit Types M : vertex -> mark. (* marks *)
Implicit Types I : vertex -> set vertex. (* incoming vertices *)

Local Ltac auto_tilde ::= eauto with graph maths.
Local Ltac done ::= solve [autos~].

(******************************************************************************)

Lemma list_of_parents_spec :
  specZ [cost \in_O (fun n => n)] (
    forall g x y acc G M Ms L I P edge,
    reachable (with_parents P edge) x y ->
    (forall z p,
      z \in vertices G ->
      P z = Some p ->
      p \in vertices G) ->
    (forall x, ~ tclosure edge x x) ->
    x \in vertices G ->
    y \in vertices G ->
    app list_of_parents [g y x acc]
      PRE (IsRawGraph g G L M Ms I P)
      POST (fun l' => Hexists l,
        \$ (- cost (length l)) \*
        IsRawGraph g G L M Ms I P \*
        \[ l' = l ++ acc /\
           If x = y then l = nil
           else is_path (with_parents P edge) l x y ])).
Proof.
  xspecO_refine recursive. introv _M D _g.
  introv Hpath Hvis HA Hx Hy.
  tests Hxy: (x = y).
  { xcf. xpay. credr2l. hsimpl.
    xapps. credr2l. hsimpl. xif; [| now false].
    xret. hsimpl (@nil vertex). 2: auto.
    hsimpl_credits. rewrite le_zarith. rew_list. defer. }

  forwards [l Hl]: tclosure_is_path x y.
  { forwards~: rtclosure_inv_rclosure_or_tclosure.
    branches~. false. }
  clear Hpath. revert acc y Hy Hxy Hl.
  induction l as [| z l' IHl] using list_ind_last.
  { intros. forwards [? ?]: is_path_nil_inv Hl.
    xcf. xpay. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xif; [now false|].
    xapps~. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xif; [|now false].
    xret. hsimpl (@nil vertex). rew_listx. 2: split~.
    hsimpl_credits. rewrite le_zarith. defer. }
  { intros. forwards~ [? He]: is_path_last_inv Hl.
    clear Hl. destruct He as [He HPy].
    xcf. xpay. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xif; [now false|].
    xapps~. credr2l. hsimpl.
    xapps~. credr2l. hsimpl.
    xif.
    { subst z. false. apply (HA x). applys covariant_tclosure.
      2: eauto using is_path_tclosure. rel_crush. }
    lets~: IHl z __ __ __. xapp~.
    intro l''. hpull. intros ll [Hl'' ?]. hsimpl (ll & z).
    { rew_list. hsimpl_credits. rewrite le_zarith.
      asserts~ Hll: (0 <= length ll). generalize ll Hll. defer. }
    rew_listx. split~. applys~ is_path_last. split~. }

  close_cost.
  begin defer assuming a b c. exists (fun n => If 0 <= n then a*n+b else c). split.
  { splits; (intros; repeat case_if~; pols; defer). }
  cleanup_cost.
  { defer?: (0 <= a). intros ? ? ?. do 2 case_if; try math_nia.
    defer?:(c <= b). math_nia. }
  { apply dominated_transitive with (fun n:Z_filterType => a*n+b).
    { apply dominated_ultimately_eq. exists 0. intros. case_if~. }
    dominated. }
  { intros. deferred;intros. case_if~. defer?:(0 <= b). math_nia. defer. }
  end defer. elia.
Qed.

Hint Extern 1 (RegisterSpec list_of_parents) =>
  Provide (provide_specO list_of_parents_spec).

Lemma compute_cycle_spec :
  specZ [cost \in_O (fun n => n)] (
    forall g v w z t G M Ms L I P edge,
    (forall z p,
      z \in vertices G ->
      P z = Some p ->
      p \in vertices G) ->
    (forall x, ~ tclosure edge x x) ->
    v \in vertices G -> w \in vertices G ->
    z \in vertices G -> t \in vertices G ->
    v <> w -> z <> t ->
    reachable (with_parents P edge) w z ->
    edge z t ->
    reachable (with_rev_parents P edge) t v ->
    app compute_cycle [g v w z t]
      PRE (IsRawGraph g G L M Ms I P)
      POST (fun l =>
        \$ (- cost (length l)) \*
        IsRawGraph g G L M Ms I P \*
        \[ is_path edge l w v ])).
Proof.
  xspecO_refine recursive. introv _M _D _g. introv.
  intros HinG HA Hv Hw Hz Ht Hvw Hzt HPwz HEzt HPtv.
  xcf. xpay. credr2l. hsimpl.
  forwards~: reachable_with_rev_parents_rev.
  xapp~ as ll.
  { intros x Hxx. apply (HA x). applys~ use_tclosure_reverse. }
  intros ltv. rew_list. intros [-> Hltv].
  xapp~. intros ll. hpull; => lwz [-> Hlwv].
  hsimpl_credits.
  { rewrite le_zarith. rew_list. pols.
    asserts~ HH1: (0 <= length lwz). asserts~ HH2: (0 <= length ltv).
    generalize (length lwz) (length ltv) HH1 HH2. defer. }
  { case_if; case_if; subst.
    { rew_list. constructors~.



End ComputeCycle.

Hint Extern 1 (RegisterSpec list_of_parents) =>
  Provide (provide_specO list_of_parents_spec).
