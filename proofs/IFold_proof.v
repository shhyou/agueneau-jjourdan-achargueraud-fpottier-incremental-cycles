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

Hint Extern 1 (RegisterSpec ifold) =>
  Provide ifold_spec.


(* Derived spec, where the invariant takes the list of *remaining* elements,
   instead of the list of already visited ones.
*)
Lemma ifold_remaining_spec : forall A B Inv (l: list A) (f:func),
  (forall x xs (accu:B),
     suffix (x :: xs) l ->
     app f [x accu]
       PRE (Inv (x :: xs) accu true)
       POST (fun '(accu, continue) => Inv xs accu continue)) ->
  forall accu,
  app ifold [f l accu]
    PRE (Inv l accu true)
    POST (fun '(accu, continue) => Hexists xs,
      Inv xs accu continue \* \[ if continue then xs = nil else suffix xs l ]).
Proof.
  introv S. intros. xapp~ l (fun xs accu continue =>
    Hexists xs', Inv xs' accu continue \* \[ xs ++ xs' = l ]
  ).

  { introv HP. xpull. intros _ xs' <-. unfold ccai_normal.
    forwards~ [xs'' ?]: use_prefix_snoc HP. subst xs'.
    xapp xs''. now exists*. intros [? ?]. hsimpl; rew_list~. }

  intros [? ?]. hsimpl. case_if; subst.
  { forwards*: self_eq_app_l_inv. }
  { exists*. }
Qed.

(******************************************************************************)

Lemma continue_with_spec : forall A (x: A),
  app continue_with [x]
    PRE \[]
    POST (fun '(y, b) => \[ y = x /\ b = true ]).
Proof. intros. xcf_go~. Qed.

Hint Extern 1 (RegisterSpec continue_with) =>
  Provide continue_with_spec.

Lemma break_with_spec : forall A (x: A),
  app break_with [x]
    PRE \[]
    POST (fun '(y, b) => \[ y = x /\ b = false ]).
Proof. intros. xcf_go~. Qed.

Hint Extern 1 (RegisterSpec break_with) =>
  Provide break_with_spec.

Ltac xbreakcontinue_core :=
  let b := fresh in
  let H := fresh in
  xapp; intros [? b]; xpull; intros [-> H];
  first [ rewrite <-isTrue_eq_false_eq, isTrue_istrue in H
        | rewrite istrue_eq_eq_true in H ];
  subst b;
  hsimpl.

Tactic Notation "xcontinue" :=
  xbreakcontinue_core.
Tactic Notation "xbreak" :=
  xbreakcontinue_core.

Tactic Notation "xcontinue" "~" :=
  xcontinue; auto_tilde.
Tactic Notation "xbreak" "~" :=
  xbreak; auto_tilde.
