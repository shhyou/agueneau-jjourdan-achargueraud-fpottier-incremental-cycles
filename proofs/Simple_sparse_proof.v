Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

Require Import TLC.LibMap TLC.LibSet TLC.LibFun.
Require Import Graph.

Open Scope set_scope.

Notation "'entry'" := (Simple_sparse_ml.Entry_ml.t_).

(******************************************************************************)
(* Axiomatized specification for ETbl *)

Parameter ETbl : forall {A: Type},
  map entry A -> ETbl_ml.t_ A -> hprop.

Hypothesis ETbl_create_spec : forall A,
  app ETbl_ml.create [tt]
    PRE \[]
    POST (fun tbl => @ETbl A empty tbl).

Hypothesis ETbl_set_spec : forall A t (k: entry) (v: A) M,
  app ETbl_ml.set [t k v]
    PRE (ETbl M t)
    POST (fun (_:unit) => ETbl M[k:=v] t).

Hypothesis ETbl_get_spec : forall A t k M `{Inhab A},
  k \indom M ->
  app ETbl_ml.get [t k]
    PRE (@ETbl A M t)
    POST (fun (v:A) => ETbl M t \* \[ v = M[k] ]).

Hypothesis ETbl_mem_spec : forall A t k M,
  app ETbl_ml.mem [t k]
    PRE (@ETbl A M t)
    POST (fun (b:bool) => ETbl M t \* \[ b = isTrue (k \indom M) ]).

(* TODO *)
(* NB: will only be used with a pure functional argument *)
(* Hypothesis ETbl_fold_spec *)

(******************************************************************************)

Notation "'node'" := (Simple_sparse_ml.node_).
Notation "'level'" := int.
Notation "'mark'" := int.

Implicit Types G : graph node.
Implicit Types L : node -> level. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

Definition outgoing G (x: node): set node :=
  \set{ y | (x, y) \in edges G }.

Definition incoming G L (y: node): set node :=
  \set{ x | (x, y) \in edges G /\ L x = L y }.

Definition map_of {A B} (f: A -> B) (D: set A): map A B :=
  fun x => If x \in D then Some (f x) else None.

Definition on_nodes {A} G (f: node -> A): map node A :=
  map_of f (nodes G).

Definition GraphImpl G L M I (r: loc): hprop :=
  Hexists Ltbl Mtbl outgoing_tbl incoming_tbl fresh_mark,
  r ~> `{
      level' := Ltbl;
      mark' := Mtbl;
      outgoing' := outgoing_tbl;
      incoming' := incoming_tbl;
      nb_nodes' := card (nodes G);
      nb_edges' := card (edges G);
      fresh_mark' := fresh_mark
  } \*
  Ltbl ~> ETbl (on_nodes G L) \*
  Mtbl ~> ETbl (on_nodes G M) \*
  outgoing_tbl ~> ETbl (on_nodes G (outgoing G)) \*
  incoming_tbl ~> ETbl (on_nodes G I) \*
  \[ forall n, n \in nodes G -> M n < fresh_mark ].

Lemma get_fresh_mark_spec : forall g G L M I,
  app get_fresh_mark [g]
    PRE (g ~> GraphImpl G L M I)
    POST (fun (m:mark) =>
      g ~> GraphImpl G L M I \*
      \[ forall n, n \in nodes G -> M n <> m ]).
Admitted.

Lemma get_mark_spec : forall g G L M I (x:node),
  x \in nodes G ->
  app get_mark [g x]
    PRE (g ~> GraphImpl G L M I)
    POST (fun (m:mark) =>
      g ~> GraphImpl G L M I \* \[ m = M x ]).
Admitted.

Lemma set_mark_spec : forall g G L M I (x:node) (m:mark),
  x \in nodes G ->
  app set_mark [g x m]
    PRE (g ~> GraphImpl G L M I)
    POST (fun (_:unit) =>
      g ~> GraphImpl G L (fupdate M x m) I).
Admitted.

(* TODO: proper graph update operations, in Graph.v *)
Parameter graph_add_node : forall {N}, graph N -> N -> graph N.

(* TODO: for this spec to be provable, we need to specify and exploit the value
   of L M and I outside of their domain, so that they match the default values
   put by add_node. *)
Lemma add_node_spec : forall g G L M I (e:entry),
  app add_node [g e]
    PRE (g ~> GraphImpl G L M I)
    POST (fun (_:unit) =>
      g ~> GraphImpl (graph_add_node G e) L M I).
Admitted.

(******)

Record Inv G L I : Prop := {
  Inv_acyclic :
    forall x y,
    x <> y ->
    reachable G x y -> reachable G y x ->
    False;
  Inv_pseudotopo :
    forall x y,
    (x, y) \in edges G ->
    L x <= L y;
  Inv_incoming :
    forall x y,
    x \in I y <-> ((x, y) \in edges G /\ L x = L y);
}.

(* alternatively, "I = incoming G L" ? *)

Definition Graph G L M (r: loc): hprop :=
  Hexists I,
  r ~> GraphImpl G L M I
  \* \[ Inv G L I ].
