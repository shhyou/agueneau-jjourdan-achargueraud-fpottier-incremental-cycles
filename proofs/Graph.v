Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.

Require Import GraphModel GraphImpl GraphInv.

(******************************************************************************)
(* The representation predicate for the whole graph with invariants. *)

Section Graph.

Context `{GM: GraphModel node}.

Definition Graph G L M r: hprop :=
  Hexists I,
  r ~> GraphImpl G L M I
  \* \$ potential G L (* TODO change *)
  \* \[ Inv G L I ].

(* Boilerplate lemmas for folding/unfolding the predicate *)

Lemma Graph_open : forall r G L M,
  r ~> Graph G L M ==>
  Hexists I, r ~> GraphImpl G L M I \* \$ potential G L \* \[ Inv G L I ].
Proof. intros. xunfolds~ Graph. Qed.

Lemma Graph_close : forall r G L M I,
  Inv G L I ->
  r ~> GraphImpl G L M I \* \$ potential G L ==> r ~> Graph G L M.
Proof. intros. xunfolds~ Graph. Qed.

End Graph.

Arguments Graph_close : clear implicits.
Hint Extern 1 (RegisterOpen (Graph _ _ _)) =>
  Provide (@Graph_open _).
Hint Extern 1 (RegisterClose (GraphImpl _ _ _ _)) =>
  Provide (@Graph_close _).
