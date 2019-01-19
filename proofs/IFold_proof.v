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

Require Import TLCBuffer LibTacticsExtra.
Require Import BigO.CFMLBigO.
Require Import Psatz.

(******************************************************************************)

Lemma interruptible_fold_spec :
  spec1 [cost] (
    forall A (l: list A) B Inv (f:func),
    (forall x xs (acc:B),
       prefix (xs & x) l ->
       app f [x acc]
         PRE (Inv xs acc false)
         POST (fun ret =>
           match ret with
           | Continue acc => Inv (xs & x) acc false \* \$ cost tt
           | Break acc => Inv (xs & x) acc true
           end)) ->
    forall acc,
    app interruptible_fold [f l acc]
      PRE (Inv nil acc false \* \$ cost tt)
      POST (fun '(acc, interrupted) => Hexists xs,
        Inv xs acc interrupted \*
        \[ if interrupted then prefix xs l else xs = l ])).
Proof.
  xspecO_refine recursive. intros costf M D ?. intros.
  pose (l' := l).
  enough (
    PRE Inv nil acc false \* \$ costf tt
    POST fun '(acc, interrupted) =>
         Hexists xs,
         Inv xs acc interrupted \*
         \[ (if interrupted then prefix xs l else xs = l )]
    CODE (app interruptible_fold [f l' acc])
  ) by auto.
  pose (xs := @nil A). change (Inv nil acc false) with (Inv xs acc false).
  asserts~ HH: (xs ++ l' = l). gen acc. revert HH.
  generalize l' xs. subst xs l'.
  induction l'.
  { intros. rew_listx in HH. xcf.
    weaken. xpay. xmatch. xrets~. rew_cost. defer. }
  { introv E. xcf.
    weaken. xpay. xmatch;[]. xlet as ret. xapps~.
    { rewrite <-E. applys~ prove_prefix_snoc. }
    xmatch.
    { (* Continue *) xapp. rew_list~. }
    { (* Break *) xrets~. applys* prove_prefix_snoc. }
    { rew_cost. defer. } }
  close_cost.

  exists (fun (_:unit) => 1). repeat split; try math.
  cleanup_cost. monotonic. dominated. math.
Qed.

Hint Extern 1 (RegisterSpec interruptible_fold) =>
  Provide (provide_specO interruptible_fold_spec).

(* Derived spec, where the invariant takes the list of *remaining* elements,
   instead of the list of already visited ones.
*)
Lemma interruptible_fold_remaining_spec :
  spec1 [cost] (
    forall A B Inv (l: list A) (f:func),
    (forall x xs (acc:B),
       suffix (x :: xs) l ->
       app f [x acc]
         PRE (Inv (x :: xs) acc false)
         POST (fun ret =>
           match ret with
           | Continue acc => Inv xs acc false \* \$ cost tt
           | Break acc => Inv xs acc true
           end)) ->
    forall acc,
    app interruptible_fold [f l acc]
      PRE (Inv l acc false \* \$ cost tt)
      POST (fun '(acc, interrupted) => Hexists xs,
        Inv xs acc interrupted \*
        \[ if interrupted then suffix xs l else xs = nil ])
  ).
Proof.
  xspecO (cost interruptible_fold_spec).
  { introv S. intros.
    xapp~ l (fun xs accu interrupted =>
      Hexists xs', Inv xs' accu interrupted \* \[ xs ++ xs' = l ]
    ).
    { introv HP. xpull. intros xs' <-.
      forwards~ [xs'' ?]: use_prefix_snoc HP. subst xs'.
      xapp xs''. now exists*. intros ret. destruct ret; hsimpl; rew_list~. }
    { intros [? ?]. hsimpl. case_if; subst.
      { exists*. }
      { forwards*: self_eq_app_l_inv. } }
  }
  ultimately_greater. monotonic. dominated.
Qed.

(******************************************************************************)

Ltac xbreak :=
  (* FIXME *) apply xret_lemma; hsimpl_autorefine_credits.
Tactic Notation "xbreak" "~" :=
  xbreak; auto_tilde.
Ltac xcontinue :=
  (* FIXME *) apply xret_lemma; hsimpl_autorefine_credits.
Tactic Notation "xcontinue" "~" :=
  xcontinue; auto_tilde.
