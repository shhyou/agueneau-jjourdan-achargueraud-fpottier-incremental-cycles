Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.

Require Import GraphModel GraphImpl GraphInv.

(******************************************************************************)
(* The representation predicate for the whole graph with invariants. *)

Section Graph.

Context `{CG: ConcreteGraph node}.

Definition Graph G L M E (r: loc): hprop :=
  Hexists I,
  r ~> GraphImpl G L M I E
  \* \[ Inv G L I E ].

(* Boilerplate lemmas for folding/unfolding the predicate *)

Lemma Graph_open : forall r G L M E,
  r ~> Graph G L M E ==>
  Hexists I, r ~> GraphImpl G L M I E \* \[ Inv G L I E ].
Proof. intros. xunfolds~ Graph. Qed.

Lemma Graph_close : forall r G L M I E,
  Inv G L I E ->
  r ~> GraphImpl G L M I E ==> r ~> Graph G L M E.
Proof. intros. xunfolds~ Graph. Qed.

End Graph.

Arguments Graph_close : clear implicits.
Hint Extern 1 (RegisterOpen (Graph _ _ _ _)) =>
  Provide (@Graph_open _).
Hint Extern 1 (RegisterClose (GraphImpl _ _ _ _ _)) =>
  Provide (@Graph_close _).
