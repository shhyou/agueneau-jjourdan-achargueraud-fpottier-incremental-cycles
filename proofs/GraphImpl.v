Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

From TLC Require Import LibFun.
Require Import TLCBuffer.
Require Import GraphModel.

Open Scope graph_scope.

Notation graph_ml := Simple_sparse_ml.graph_.
Notation node := Simple_sparse_ml.node_.
Notation mark := Simple_sparse_ml.mark_.

Section GraphImpl.

Context `{GraphModel node}.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)

(******************************************************************************)

Parameter GraphImpl :
  graph node ->
  (node -> int) ->
  (node -> mark) ->
  (node -> set node) ->
  graph_ml -> hprop.

Parameter get_fresh_mark_spec : forall g G L M I,
  app get_fresh_mark [g]
    INV (g ~> GraphImpl G L M I)
    POST (fun (m:mark) => \[ forall n, M n <> m ]).

(* TODO: generalize to an equivalence relation on nodes *)
Parameter node_eq_spec : forall (x y: node),
  app node_eq [x y]
    PRE \[]
    POST \[= isTrue (x = y)].

(* TODO: generalize to an equivalence relation on marks *)
Parameter mark_eq_spec : forall (m n: mark),
  app mark_eq [m n]
    PRE \[]
    POST \[= isTrue (m = n)].

Parameter get_mark_spec : forall g G L M I (x: node),
  x \in nodes G ->
  app get_mark [g x]
    INV (g ~> GraphImpl G L M I)
    POST \[= M x].

Parameter set_mark_spec : forall g G L M I (x: node) (m: mark),
  x \in nodes G ->
  app set_mark [g x m]
    PRE (g ~> GraphImpl G L M I)
    POST (fun (_:unit) => g ~> GraphImpl G L (fupdate M x m) I).

Parameter get_level_spec : forall g G L M I (x: node),
  x \in nodes G ->
  app get_level [g x]
    INV (g ~> GraphImpl G L M I)
    POST \[= L x].

Parameter set_level_spec : forall g G L M I (x: node) (l: int),
  x \in nodes G ->
  app set_level [g x l]
    PRE (g ~> GraphImpl G L M I)
    POST (fun (_:unit) => g ~> GraphImpl G (fupdate L x l) M I).

Parameter incoming_spec : forall g G L M I (x: node),
  x \in nodes G ->
  app Simple_sparse_ml.incoming [g x]
    INV (g ~> GraphImpl G L M I)
    POST (fun (xs: list node) => \[ noduplicates xs /\ to_set xs = I x ]).

Parameter clear_incoming_spec : forall g G L M I (x: node),
  x \in nodes G ->
  app clear_incoming [g x]
    PRE (g ~> GraphImpl G L M I)
    POST (# g ~> GraphImpl G L M (fupdate I x \{})).

Parameter add_incoming_spec : forall g G L M I (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app add_incoming [g x y]
    PRE (g ~> GraphImpl G L M I)
    POST (# g ~> GraphImpl G L M (fupdate_add I x y)).

Parameter set_incoming_singleton_spec : forall g G L M I (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app set_incoming_singleton [g x y]
    PRE (g ~> GraphImpl G L M I)
    POST (# g ~> GraphImpl G L M (fupdate I x \{y})).

Parameter outgoing_spec : forall g G L M I (x: node),
  x \in nodes G ->
  app Simple_sparse_ml.outgoing [g x]
    INV (g ~> GraphImpl G L M I)
    POST (fun (xs: list node) => \[ noduplicates xs /\ to_set xs = out_edges G x ]).

Parameter unsafe_add_edge_spec : forall g G L M I (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app unsafe_add_edge [g x y]
    PRE (g ~> GraphImpl G L M I)
    POST (fun (_:unit) =>
      let I' := If L x = L y then fupdate_add I y x else I in
      g ~> GraphImpl (G \+> (x, y)) L M I').

Parameter check_edge_spec : forall g G L M I (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app check_edge [g x y]
    INV (g ~> GraphImpl G L M I)
    POST \[= isTrue (has_edge G x y) ].

End GraphImpl.

Hint Extern 1 (RegisterSpec get_fresh_mark) => Provide get_fresh_mark_spec.
Hint Extern 1 (RegisterSpec node_eq) => Provide node_eq_spec.
Hint Extern 1 (RegisterSpec mark_eq) => Provide mark_eq_spec.
Hint Extern 1 (RegisterSpec get_mark) => Provide get_mark_spec.
Hint Extern 1 (RegisterSpec set_mark) => Provide set_mark_spec.
Hint Extern 1 (RegisterSpec get_level) => Provide get_level_spec.
Hint Extern 1 (RegisterSpec set_level) => Provide set_level_spec.
Hint Extern 1 (RegisterSpec incoming) => Provide incoming_spec.
Hint Extern 1 (RegisterSpec clear_incoming) => Provide clear_incoming_spec.
Hint Extern 1 (RegisterSpec add_incoming) => Provide add_incoming_spec.
Hint Extern 1 (RegisterSpec set_incoming_singleton) =>
  Provide set_incoming_singleton_spec.
Hint Extern 1 (RegisterSpec outgoing) => Provide outgoing_spec.
Hint Extern 1 (RegisterSpec unsafe_add_edge) =>
  Provide unsafe_add_edge_spec.
Hint Extern 1 (RegisterSpec check_edge) => Provide check_edge_spec.