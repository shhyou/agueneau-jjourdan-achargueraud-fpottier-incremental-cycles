From TLC Require Import LibFun LibTactics LibIntTactics.
Require Import ZArith.

Ltac invp :=
  match goal with H: (_,_) = (_,_) |- _ => inversion H end.

Ltac case_max :=
  match goal with |- context [Z.max ?n ?m] =>
    destruct (Z.max_spec_le n m) as [(_ & ->) | (_ & ->)]
  end.

(* sig/sigT -> exists, using the [indefinite_description] axiom. *)

Require Import TLC.LibAxioms.

Lemma classify_sigT_sig : forall A B P,
  { a : A | exists (b : B),  P a b } ->
  sigT (fun a : A => { b : B | P a b }).
Proof.
  intros * H. destruct H as [a Ha]. exists a.
  apply indefinite_description. auto.
Qed.

Lemma weaken_sigT : forall A (P P' : A -> Type),
  (forall a, P a -> P' a) ->
  sigT P ->
  sigT P'.
Proof. intros * H X. destruct X. eauto. Qed.

Ltac classify_sigT_sig :=
  lazymatch goal with
  | |- sigT _ =>
    first [
      apply classify_sigT_sig
    | let x := fresh "x" in
      let X := fresh "X" in
      eapply weaken_sigT;
      [intros x X;
       classify_sigT_sig;
       apply X |];
      classify_sigT_sig
    ]
  end.

Ltac classifysig :=
  try classify_sigT_sig; apply indefinite_description.

Goal (exists a b, a + b = 0) ->
     sigT (fun a => sig (fun b => a +b = 0)).
  intro. classifysig. auto.
Qed.

Goal
  (exists a b c d e, a + b = c /\ d + e = 0) ->
  sigT (fun a => sigT (fun b => sigT (fun c => sigT (fun d => sig (fun e => a + b = c /\ d + e = 0))))).
  intro. classifysig. auto.
Qed.

(******************************************************************************)
Open Scope Z_scope.

Class Add (a b c : Z) :=
  MkAdd : c = a + b.

Instance Add0l a : Add 0 a a.
Proof. reflexivity. Qed.
Instance Add0r a : Add a 0 a.
Proof. unfold Add. now rewrite Z.add_0_r. Qed.
Instance Add_default a b : Add a b (a+b) | 5.
Proof. reflexivity. Qed.

Class Mul (a b c : Z) :=
  MkMul : c = a * b.

Instance Mul0l a : Mul 0 a 0.
Proof. reflexivity. Qed.
Instance Mul0r a : Mul a 0 0.
Proof. unfold Mul. now rewrite Z.mul_0_r. Qed.
Instance Mul1l a : Mul 1 a a.
Proof. unfold Mul. now rewrite Z.mul_1_l. Qed.
Instance Mul1r a : Mul a 1 a.
Proof. unfold Mul. now rewrite Z.mul_1_r. Qed.
Instance Mul_default a b : Mul a b (a*b) | 5.
Proof. reflexivity. Qed.

Class FactorBy (f: Z) (a b c : Z) :=
  MkFactorBy : a = b * f + c.

Instance FactorBy_add f a1 a2 b1 b2 c1 c2 b c :
  FactorBy f a1 b1 c1 ->
  FactorBy f a2 b2 c2 ->
  Add b1 b2 b ->
  Add c1 c2 c ->
  FactorBy f (a1 + a2) b c.
Proof. intros -> -> -> ->. unfold FactorBy. math_nia. Qed.

Instance FactorBy_mul_f_l f a :
  FactorBy f (f * a) a 0.
Proof. unfold FactorBy. math_nia. Qed.

Instance FactorBy_mul_f_r f a :
  FactorBy f (a * f) a 0.
Proof. unfold FactorBy. math_nia. Qed.

Instance FactorBy_default f a :
  FactorBy f a 0 a | 20.
Proof. unfold FactorBy. math_nia. Qed.
