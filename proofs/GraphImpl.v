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
Require Import Entry.

Open Scope graph_scope.

Section GraphImpl.

Definition node := Simple_sparse_ml.node_.
Definition mark := int.

Context `{GraphModel node}.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

(******************************************************************************)

(* Representation predicate for sets of entries, defined as a map from entries
   to unit *)

Definition ESet : set entry -> loc -> hprop :=
  fun S l => ETbl Id (const_on S tt) l.

(* Representation predicate for sets of entries, defined as lists (without
   duplicates). *)

Definition ESetL : set entry -> list entry -> hprop :=
  fun S l => \[ S = to_set l /\ noduplicates l ].

(******************************************************************************)

(* Representation predicate for a map associating data to nodes. Its model is a
   total function, which is required to be equal to [default] outside of the
   domain (the nodes of the graph).
*)

Definition NodeData {A a} (R: A -> a -> hprop) (G: graph node) (default: A):
  (entry -> A) -> ETbl_ml.t_ a -> hprop :=
  fun f tbl =>
    tbl ~> ETbl R (map_of f (nodes G)) \*
    \[ forall x, x \notin (nodes G) -> f x = default ].

(******************************************************************************)

Definition GraphImpl G L M I E (r: loc): hprop :=
  Hexists Lr Mr Or Ir fresh_mark,
  r ~> `{
      level' := Lr;
      mark' := Mr;
      outgoing' := Or;
      incoming' := Ir;
      fresh_mark' := fresh_mark
  } \*
  Lr ~> NodeData Id G 1 L \*
  Mr ~> NodeData Id G (-1) M \*
  Ir ~> NodeData ESetL G \{} I \*
  Or ~> NodeData ESet G \{} (out_edges G) \*
  \[
     forall n, n \in nodes G -> M n < fresh_mark /\
     0 <= fresh_mark
  ].

(***********)
Global Opaque entry node.

Lemma get_fresh_mark_spec : forall g G L M I E,
  app get_fresh_mark [g]
    INV (g ~> GraphImpl G L M I E)
    POST (fun (m:mark) => \[ forall n, M n <> m ]).
Proof.
  (* introv. xcf. xunfold GraphImpl. xpull. intros. xgo. *)
  (* { intros. subst. specializes H n ___. math. } *)
  (* { intros. subst. specializes H n ___. math. } *)
Admitted.

(* TODO: generalize to an equivalence relation on nodes *)
Lemma node_eq_spec : forall (x y: node),
  app node_eq [x y]
    PRE \[]
    POST \[= isTrue (x = y)].
Proof. xcf_go~. Qed.

(* TODO: generalize to an equivalence relation on marks *)
Lemma mark_eq_spec : forall (m n: mark),
  app mark_eq [m n]
    PRE \[]
    POST \[= isTrue (m = n)].
Proof. xcf_go~. xpolymorphic_eq. Qed.

Lemma get_mark_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app get_mark [g x]
    INV (g ~> GraphImpl G L M I E)
    POST \[= M x].
Admitted.

Lemma set_mark_spec : forall g G L M I E (x: node) (m: mark),
  x \in nodes G ->
  app set_mark [g x m]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (_:unit) => g ~> GraphImpl G L (fupdate M x m) I E).
Admitted.

Lemma get_level_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app get_level [g x]
    INV (g ~> GraphImpl G L M I E)
    POST \[= L x].
Admitted.

Lemma set_level_spec : forall g G L M I E (x: node) (l: int),
  x \in nodes G ->
  app set_level [g x l]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (_:unit) => g ~> GraphImpl G (fupdate L x l) M I E).
Admitted.

Lemma incoming_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app Simple_sparse_ml.incoming [g x]
    INV (g ~> GraphImpl G L M I E)
    POST (fun (xs: list node) => \[ noduplicates xs /\ to_set xs = I x ]).
Admitted.

Lemma clear_incoming_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app clear_incoming [g x]
    PRE (g ~> GraphImpl G L M I E)
    POST (# g ~> GraphImpl G L M (fupdate I x \{}) E).
Admitted.

(* TODO: bag instance for fupdate? to benefit from notation *)
Lemma add_incoming_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app add_incoming [g x y]
    PRE (g ~> GraphImpl G L M I E)
    POST (# g ~> GraphImpl G L M (fupdate_add I x y) E).
Admitted.

Lemma set_incoming_singleton_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app set_incoming_singleton [g x y]
    PRE (g ~> GraphImpl G L M I E)
    POST (# g ~> GraphImpl G L M (fupdate I x \{y}) E).
Admitted.

(* TODO: for this spec to be provable, we need to specify and exploit the value
   of L M and I outside of their domain, so that they match the default values
   put by add_node. *)
Lemma add_node_spec : forall g G L M I E (e: entry),
  e \notindom E ->
  app add_node [g e]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (n:node) => g ~> GraphImpl (G \++ e) L M I E[e:=n]).
Proof.
  Transparent node.
  Transparent entry.
  (* ... *)
Admitted.

(* Poorly stated specification? (because of the disjunction) *)
Lemma node_of_entry_spec : forall g G L M I E (e: entry),
  app node_of_entry [g e]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (n:node) =>
      If e \indom E then (
        g ~> GraphImpl G L M I E \* \[ n = E[e] ]
      ) else (
        g ~> GraphImpl (G \++ e) L M I E[e:=n]
      )).
Admitted.

Lemma outgoing_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app Simple_sparse_ml.outgoing [g x]
    INV (g ~> GraphImpl G L M I E)
    POST (fun (xs: list node) => \[ noduplicates xs /\ to_set xs = out_edges G x ]).
Proof.
  xcf. xunfold GraphImpl. xpull; intros Lr Mr Or Ir fresh_mark ?.
  xapps. admit. (* TODO *)
Qed.

Lemma unsafe_add_edge_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app unsafe_add_edge [g x y]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (_:unit) =>
      let I' := If L x = L y then fupdate_add I y x else I in
      g ~> GraphImpl (G \+> (x, y)) L M I' E).
Admitted.

Lemma check_edge_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app check_edge [g x y]
    INV (g ~> GraphImpl G L M I E)
    POST \[= isTrue (has_edge G x y) ].
Admitted.

End GraphImpl.

Global Opaque GraphImpl.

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
Hint Extern 1 (RegisterSpec node_of_entry) =>
  Provide node_of_entry_spec.
Hint Extern 1 (RegisterSpec outgoing) => Provide outgoing_spec.
Hint Extern 1 (RegisterSpec unsafe_add_edge) =>
  Provide unsafe_add_edge_spec.
Hint Extern 1 (RegisterSpec check_edge) => Provide check_edge_spec.