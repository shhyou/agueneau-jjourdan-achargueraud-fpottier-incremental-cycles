Require Import CFML.CFLib.
Require Import BigO.HeapTactics BigO.CFMLBigO.
Require Import ssreflect.

Class GetFrame (h1 h2 h3 : hprop) :=
  MkGetFrame: h1 = h2 \* h3.

Class GetFrame' (h1 h2 h3 : hprop) :=
  MkGetFrame': GetFrame h1 h2 h3.

Instance GetFrame_of': forall h1 h2 h3,
  GetFrame' h1 h2 h3 ->
  GetFrame h1 h2 h3.
Proof. eauto. Qed.

Hint Mode GetFrame' ! - - : typeclass_instances.

Instance GetFrame'_star_l: forall h1 h1' f h2 h1'h2,
  GetFrame h1 h1' f ->
  Star h1' h2 h1'h2 ->
  GetFrame' (h1 \* h2) h1'h2 f.
Proof.
  introv -> <-. unfold GetFrame', GetFrame.
  rewrite -!star_assoc. fequal.
  now rewrite star_comm.
Qed.

Instance GetFrame'_star_r: forall h1 h2 h2' f h1h2',
  GetFrame h2 h2' f ->
  Star h1 h2' h1h2' ->
  GetFrame' (h1 \* h2) h1h2' f.
Proof.
  introv -> <-. unfold GetFrame', GetFrame.
  now rewrite -!star_assoc.
Qed.

Instance GetFrame_evar: forall h,
  IsEvar h ->
  GetFrame h \[] h.
Proof. introv _. unfold GetFrame. now rewrite star_neutral_l. Qed.

Lemma piggybank_split_for_later: forall h1 h1' p p1 p2 h2 h2' hf H p1h1' h2'H,
  GetCreditsEvar h1 h1' p ->
  GetFrame h2 h2' hf ->
  Unify p (p1 + p2) ->
  Unify hf (\$ ⟨p2⟩ \* H) ->
  Star (\$ ⟨p1⟩) h1' p1h1' ->
  Star h2' H h2'H ->
  p1h1' ==> h2'H ->
  h1 ==> h2.
Proof.
  introv -> -> -> -> <- <- HH. rewrite credits_split_eq credits_refine_eq.
  rewrite credits_refine_eq in HH. hchange HH. hsimpl.
Qed.

Ltac piggybank_split_for_later :=
  eapply piggybank_split_for_later; [ once (typeclasses eauto) .. |].
