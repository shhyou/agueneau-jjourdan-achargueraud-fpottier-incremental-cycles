Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.
Require Import BigO.CFMLBigO.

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

Definition I_add_edge L I x y :=
  If L x = L y then fupdate_add I y x else I.

(******************************************************************************)

Parameter GraphImpl :
  graph node ->
  (node -> int) ->
  (node -> mark) ->
  (node -> set node) ->
  graph_ml -> hprop.

Parameter GraphImpl_affine : forall g G L M I,
  affine (g ~> GraphImpl G L M I).

Parameter get_fresh_mark_spec :
  spec1 [cost]
    (forall g G L M I,
     app get_fresh_mark [g]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun (m:mark) => g ~> GraphImpl G L M I \* \[ forall n, M n <> m ])).

(* TODO: generalize to an equivalence relation on nodes *)
Parameter node_eq_spec :
  spec1 [cost]
    (forall (x y: node),
     app node_eq [x y]
       PRE (\$ cost tt)
       POST \[= isTrue (x = y)]).

(* TODO: generalize to an equivalence relation on marks *)
Parameter mark_eq_spec :
  spec1 [cost]
    (forall (m n: mark),
     app mark_eq [m n]
       PRE (\$ cost tt)
       POST \[= isTrue (m = n)]).

Parameter get_mark_spec :
  spec1 [cost]
    (forall g G L M I (x: node),
     x \in nodes G ->
     app get_mark [g x]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun m => g ~> GraphImpl G L M I \* \[m = M x])).

Parameter set_mark_spec :
  spec1 [cost]
    (forall g G L M I (x: node) (m: mark),
     x \in nodes G ->
     app set_mark [g x m]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun (_:unit) => g ~> GraphImpl G L (fupdate M x m) I)).

Parameter get_level_spec :
  spec1 [cost]
    (forall g G L M I (x: node),
     x \in nodes G ->
     app get_level [g x]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun l => g ~> GraphImpl G L M I \* \[l = L x])).

Parameter set_level_spec :
  spec1 [cost]
    (forall g G L M I (x: node) (l: int),
     x \in nodes G ->
     app set_level [g x l]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun (_:unit) => g ~> GraphImpl G (fupdate L x l) M I)).

Parameter incoming_spec :
  spec1 [cost]
    (forall g G L M I (x: node),
     x \in nodes G ->
     app Simple_sparse_ml.incoming [g x]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun (xs: list node) => g ~> GraphImpl G L M I \*
         \[ noduplicates xs /\ to_set xs = I x ])).

Parameter clear_incoming_spec :
  spec1 [cost]
    (forall g G L M I (x: node),
     x \in nodes G ->
     app clear_incoming [g x]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (# g ~> GraphImpl G L M (fupdate I x \{}))).

Parameter add_incoming_spec :
  spec1 [cost]
    (forall g G L M I (x y: node),
     x \in nodes G ->
     y \in nodes G ->
     app add_incoming [g x y]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (# g ~> GraphImpl G L M (fupdate_add I x y))).

Parameter set_incoming_singleton_spec :
  spec1 [cost]
    (forall g G L M I (x y: node),
     x \in nodes G ->
     y \in nodes G ->
     app set_incoming_singleton [g x y]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (# g ~> GraphImpl G L M (fupdate I x \{y}))).

Parameter outgoing_spec :
  spec1 [cost]
    (forall g G L M I (x: node),
     x \in nodes G ->
     app Simple_sparse_ml.outgoing [g x]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun (xs: list node) => g ~> GraphImpl G L M I \*
          \[ noduplicates xs /\ to_set xs = out_edges G x ])).

Parameter unsafe_add_edge_spec :
  spec1 [cost]
    (forall g G L M I (x y: node),
     x \in nodes G ->
     y \in nodes G ->
     app unsafe_add_edge [g x y]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun (_:unit) =>
         g ~> GraphImpl (G \+> (x, y)) L M (I_add_edge L I x y))).

Parameter check_edge_spec :
  spec1 [cost]
    (forall g G L M I (x y: node),
     x \in nodes G ->
     y \in nodes G ->
     app check_edge [g x y]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun b => g ~> GraphImpl G L M I \* \[ b = isTrue (has_edge G x y) ])).

Parameter unsafe_add_node_spec :
  spec1 [cost]
    (forall g G L M I x,
     x \notin nodes G ->
     app unsafe_add_node [g x]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun (_:unit) => g ~> GraphImpl (G \++ x) L M I)).

Parameter check_node_spec :
  spec1 [cost]
    (forall g G L M I x,
     app check_node [g x]
       PRE (\$ cost tt \* g ~> GraphImpl G L M I)
       POST (fun b => g ~> GraphImpl G L M I \* \[ b = isTrue (x \in nodes G) ])).

End GraphImpl.

Hint Extern 1 (RegisterSpec get_fresh_mark) => Provide (provide_specO get_fresh_mark_spec).
Hint Extern 1 (RegisterSpec node_eq) => Provide (provide_specO node_eq_spec).
Hint Extern 1 (RegisterSpec mark_eq) => Provide (provide_specO mark_eq_spec).
Hint Extern 1 (RegisterSpec get_mark) => Provide (provide_specO get_mark_spec).
Hint Extern 1 (RegisterSpec set_mark) => Provide (provide_specO set_mark_spec).
Hint Extern 1 (RegisterSpec get_level) => Provide (provide_specO get_level_spec).
Hint Extern 1 (RegisterSpec set_level) => Provide (provide_specO set_level_spec).
Hint Extern 1 (RegisterSpec incoming) => Provide (provide_specO incoming_spec).
Hint Extern 1 (RegisterSpec clear_incoming) => Provide (provide_specO clear_incoming_spec).
Hint Extern 1 (RegisterSpec add_incoming) => Provide (provide_specO add_incoming_spec).
Hint Extern 1 (RegisterSpec set_incoming_singleton) =>
  Provide (provide_specO set_incoming_singleton_spec).
Hint Extern 1 (RegisterSpec outgoing) => Provide (provide_specO outgoing_spec).
Hint Extern 1 (RegisterSpec unsafe_add_edge) =>
  Provide (provide_specO unsafe_add_edge_spec).
Hint Extern 1 (RegisterSpec check_edge) => Provide (provide_specO check_edge_spec).
Hint Extern 1 (RegisterSpec unsafe_add_node) =>
  Provide (provide_specO unsafe_add_node_spec).
Hint Extern 1 (RegisterSpec check_node) => Provide (provide_specO check_node_spec).