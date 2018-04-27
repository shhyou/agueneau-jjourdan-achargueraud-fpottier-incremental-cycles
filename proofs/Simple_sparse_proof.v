Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

Require Import TLC.LibMap TLC.LibSet.
Require Import Graph.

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
  app ETbl_ml.add [t k v]
    PRE (ETbl M t)
    POST (fun (_:unit) => ETbl M[k:=v] t).

Hypothesis ETbl_get_spec : forall A t k M,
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

Notation "'ml_node'" := (Simple_sparse_ml.node_).
Notation "'level'" := int.
Notation "'mark'" := int.

Implicit Types G : graph.
Implicit Types L : node -> level.
Implicit Types M : node -> mark.
