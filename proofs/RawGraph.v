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
Notation vertex := Simple_sparse_ml.vertex_.
Notation mark := Simple_sparse_ml.mark_.

Section RawGraph.

Context `{GraphModel vertex}.

Implicit Types x y z : vertex.
Implicit Types G : graph vertex.
Implicit Types L : vertex -> int. (* levels *)
Implicit Types M : vertex -> mark. (* marks *)
Implicit Types I : vertex -> set vertex. (* incoming vertices *)

(******************************************************************************)

Definition I_add_edge L I x y :=
  If L x = L y then fupdate_add I y x else I.

(******************************************************************************)

Parameter IsRawGraph :
  graph_ml ->
  graph vertex ->
  (vertex -> int) ->
  (vertex -> mark) ->
  (vertex -> set vertex) ->
  hprop.

Parameter IsRawGraph_affine : forall g G L M I,
  affine (IsRawGraph g G L M I).

Parameter get_fresh_mark_spec :
  spec1 [cost]
    (forall g G L M I,
     app get_fresh_mark [g]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun (m:mark) => IsRawGraph g G L M I \* \[ forall n, M n <> m ])).

(* TODO: generalize to an equivalence relation on vertices *)
Parameter vertex_eq_spec :
  spec1 [cost]
    (forall (x y: vertex),
     app vertex_eq [x y]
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
    (forall g G L M I (x: vertex),
     x \in vertices G ->
     app get_mark [g x]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun m => IsRawGraph g G L M I \* \[m = M x])).

Parameter set_mark_spec :
  spec1 [cost]
    (forall g G L M I (x: vertex) (m: mark),
     x \in vertices G ->
     app set_mark [g x m]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun (_:unit) => IsRawGraph g G L (fupdate M x m) I)).

Parameter get_level_spec :
  spec1 [cost]
    (forall g G L M I (x: vertex),
     x \in vertices G ->
     app get_level [g x]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun l => IsRawGraph g G L M I \* \[l = L x])).

Parameter set_level_spec :
  spec1 [cost]
    (forall g G L M I (x: vertex) (l: int),
     x \in vertices G ->
     app set_level [g x l]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun (_:unit) => IsRawGraph g G (fupdate L x l) M I)).

Parameter incoming_spec :
  spec1 [cost]
    (forall g G L M I (x: vertex),
     x \in vertices G ->
     app Simple_sparse_ml.incoming [g x]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun (xs: list vertex) => IsRawGraph g G L M I \*
         \[ noduplicates xs /\ to_set xs = I x ])).

Parameter clear_incoming_spec :
  spec1 [cost]
    (forall g G L M I (x: vertex),
     x \in vertices G ->
     app clear_incoming [g x]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (# IsRawGraph g G L M (fupdate I x \{}))).

Parameter add_incoming_spec :
  spec1 [cost]
    (forall g G L M I (x y: vertex),
     x \in vertices G ->
     y \in vertices G ->
     y \notin I x ->
     app add_incoming [g x y]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (# IsRawGraph g G L M (fupdate_add I x y))).

Parameter set_incoming_singleton_spec :
  spec1 [cost]
    (forall g G L M I (x y: vertex),
     x \in vertices G ->
     y \in vertices G ->
     app set_incoming_singleton [g x y]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (# IsRawGraph g G L M (fupdate I x \{y}))).

Parameter outgoing_spec :
  spec1 [cost]
    (forall g G L M I (x: vertex),
     x \in vertices G ->
     app Simple_sparse_ml.outgoing [g x]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun (xs: list vertex) => IsRawGraph g G L M I \*
          \[ noduplicates xs /\ to_set xs = out_edges G x ])).

Parameter raw_add_edge_spec :
  spec1 [cost]
    (forall g G L M I (x y: vertex),
     x \in vertices G ->
     y \in vertices G ->
     app raw_add_edge [g x y]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun (_:unit) =>
         IsRawGraph g (G \+> (x, y)) L M (I_add_edge L I x y))).

Parameter contains_edge_spec :
  spec1 [cost]
    (forall g G L M I (x y: vertex),
     x \in vertices G ->
     y \in vertices G ->
     app contains_edge [g x y]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun b => IsRawGraph g G L M I \* \[ b = isTrue (has_edge G x y) ])).

Parameter raw_add_vertex_spec :
  spec1 [cost]
    (forall g G L M I x,
     x \notin vertices G ->
     app raw_add_vertex [g x]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun (_:unit) => IsRawGraph g (G \++ x) L M I)).

Parameter contains_vertex_spec :
  spec1 [cost]
    (forall g G L M I x,
     app contains_vertex [g x]
       PRE (\$ cost tt \* IsRawGraph g G L M I)
       POST (fun b => IsRawGraph g G L M I \* \[ b = isTrue (x \in vertices G) ])).

End RawGraph.

Hint Extern 1 (RegisterSpec get_fresh_mark) => Provide (provide_specO get_fresh_mark_spec).
Hint Extern 1 (RegisterSpec vertex_eq) => Provide (provide_specO vertex_eq_spec).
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
Hint Extern 1 (RegisterSpec raw_add_edge) =>
  Provide (provide_specO raw_add_edge_spec).
Hint Extern 1 (RegisterSpec contains_edge) => Provide (provide_specO contains_edge_spec).
Hint Extern 1 (RegisterSpec raw_add_vertex) =>
  Provide (provide_specO raw_add_vertex_spec).
Hint Extern 1 (RegisterSpec contains_vertex) => Provide (provide_specO contains_vertex_spec).