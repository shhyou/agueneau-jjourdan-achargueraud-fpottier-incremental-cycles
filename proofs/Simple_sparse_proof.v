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

Hypothesis ETbl_add_spec : forall A t (k: entry) (v: A) M,
  app ETbl_ml.add [t k v]
    PRE (ETbl M t)
    POST (fun (_:unit) => ETbl M[k:=v] t).

Hypothesis ETbl_find_spec : forall A t k M,
  app ETbl_ml.find [t k]
    PRE (@ETbl A M t)
    POST (fun (res: option A) =>
      ETbl M t \*
      \[ match res with
         | None => ~ k \indom M
         | Some v => binds M k v
         end ]).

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
