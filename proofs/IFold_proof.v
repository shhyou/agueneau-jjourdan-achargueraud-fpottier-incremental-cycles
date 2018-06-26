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

Require Import TLCBuffer CFIteration LibTacticsExtra.

(******************************************************************************)

Lemma ifold_spec : forall A (l: list A) B Inv,
  InterruptibleFold Simple_sparse_ml.ifold
    (@ccai_normal A B)
    (* permitted sequences of visited elements *)
    (fun visited => prefix visited l)
    (* complete sequences of visited elements *)
    (fun visited => visited = l)
    Inv (fun (c: list A) => \[c = l]) (fun (c: list A) => \[c = l]).
Proof.
  intros. unfold ccai_normal. intros f c S acc. xpull; intros <-.
  pose (c' := c).
  enough (
    PRE Inv nil acc true
    POST fun '(accu, continue) =>
         Hexists xs,
         \[ c = c] \* Inv xs accu continue \* \[ (if continue then xs = c else prefix xs c)]
    CODE (app ifold [f c' acc])
  ) by auto.
  pose (xs := @nil A). change (Inv nil acc true) with (Inv xs acc true).
  asserts~ HH: (xs ++ c' = c). gen S acc. revert HH.
  generalize c' xs. subst xs c'.
  induction c'.
  { intros. rew_listx in HH. xcf. xmatch. xrets~. }
  { introv E S. xcf. xmatch;[]. xlet as [accu continue]. xapps~.
    { rewrite <-E. applys~ prove_prefix_snoc. }
    xpull. intros _. xif.
    { xapp. { subst c. rew_listx~. } intros. apply~ S. }
    { xrets~. applys* prove_prefix_snoc. } }
Qed.

Hint Extern 1 (RegisterSpec Simple_sparse_ml.ifold) =>
  Provide ifold_spec.
