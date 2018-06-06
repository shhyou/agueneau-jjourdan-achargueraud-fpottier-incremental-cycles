Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

Require Import CFIteration.

Require Import TLC.LibSet TLC.LibFun TLC.LibListZ TLC.LibWf TLC.LibIntTactics.
Require TLC.LibMap TLC.LibRelation.
Require Import TLCBuffer LibRelationExtra.
Require Import Graph.

Require Import Label.Plugin.

Open Scope set_scope.
Open Scope graph_scope.

(******************************************************************************)

Definition entry := Simple_sparse_ml.Entry_ml.t_.

(* TODO: generalize to an equivalence relation on entries *)
Hypothesis Entry_equal_spec : forall (x y: entry),
  app Entry_ml.equal [x y]
    PRE \[]
    POST \[= isTrue (x = y)].

Hint Extern 1 (RegisterSpec Entry_ml.equal) => Provide Entry_equal_spec.

(******************************************************************************)
(* Axiomatized specification for ETbl.

   Possession of a table _does entails_ possession of its elements.
*)

Section ETblSpecs.
Import LibMap.

(* A table that _does not_ possesses its elements. *)
Axiom ETblRaw : forall {A: Type},
  map entry A -> ETbl_ml.t_ A -> hprop.

(* A table that _does_ possesses its elements. *)
Definition ETbl {A a: Type}:
  (A -> a -> hprop) -> map entry A -> ETbl_ml.t_ a -> hprop :=
  fun R M t =>
    Hexists (M1: map entry a) (M2: map a A),
    @ETblRaw a M1 t \* Group R M2 \*
    \[ M = map_compose M2 M1
       /\ codom M1 = dom M2
    ].

Lemma Group_Id : forall A M,
  @Group A A Id M = \[ map_is_id M ].
Admitted.

Lemma hprop_extens : forall (H1 H2: hprop),
  (H1 ==> H2) /\ (H2 ==> H1) <-> H1 = H2.
Proof.
  intros. unfold pred_incl.
  repeat intuition try extens; subst; auto.
Qed.

Hint Resolve map_is_id_on.
Ltac auto_tilde ::= rew_map; jauto.

Lemma ETbl_pure : forall A M t, @ETbl A A Id M t = @ETblRaw A M t.
Proof.
  intros. unfold ETbl. apply hprop_extens. split.
  { hpull; intros M1 M2 (-> & Hdom). rewrite Group_Id. hpull; intros HM2.
    forwards~ ->: map_compose_id_l M2 M1.
    { rewrite Hdom. apply incl_refl. (* TODO: reflexivity instance *) } }
  { hsimpl M (id_on (codom M)).
    { rewrite Group_Id. hsimpl~. }
    { rewrite dom_id_on. split~.
      forwards~ ->: map_compose_id_l. apply incl_refl. } }
Qed.

Axiom ETbl_create_spec : forall A a R,
  app ETbl_ml.create [tt]
    PRE \[]
    POST (fun tbl => @ETbl A a R empty tbl).

Axiom ETbl_set_spec : forall A a R t (k: entry) (v: a) (V: A) M,
  app ETbl_ml.set [t k v]
    PRE (ETbl R M t \* v ~> R V)
    POST (fun (_:unit) => ETbl R M[k:=V] t).

Axiom ETblRaw_get_spec : forall A t (k:entry) M `{Inhab A},
  k \indom M ->
  app ETbl_ml.get [t k]
    INV (@ETblRaw A M t)
    POST \[= M[k]].

(* Spec for [ETbl.get] using a magic wand. *)
Lemma ETbl_get_spec : forall A a R t (k:entry) M `{Inhab A} `{Inhab a},
  k \indom M ->
  app ETbl_ml.get [t k]
    PRE (@ETbl A a R M t)
    POST (fun (v:a) => Hexists (REST: hprop),
      v ~> R M[k] \* REST \*
        \[ REST \* v ~> R M[k] ==> ETbl R M t ]).
Proof.
  introv ? Hk.
  unfold ETbl. xpull; intros M1 M2 (-> & Hdom).
  forwards S: (@ETblRaw_get_spec a t k M1). { admit. }
  xapply S.
  { hsimpl. }
  { hpull. intros ->. hsimpl.
    { erewrite Group_rem with (x := M1[k]).
      (* FIXME *)
      { (* assert (M2[M1[k]] = (((map_compose M2 M1) : map entry A)[k] : A)) as -> by admit. *)
        assert (M1[k] ~> R M2[M1[k]] = \[]) as -> by admit.
        assert (M1[k] ~> R (@read entry A (map entry A) (@read_inst entry A H)
                                  (@map_compose entry a A M2 M1) k) = \[]) as -> by admit.
        assert (\GC = \[]) as -> by admit.  (* XX *)
        hsimpl. }
      { admit. (* ok *) } }
    { hsimpl M1 M2. admit. auto. } }
Qed.

Lemma ETbl_get_spec_pure : forall A t k M `{Inhab A},
  k \indom M ->
  app ETbl_ml.get [t k]
    INV (@ETbl A A Id M t)
    POST \[= M[k]].
Proof. introv Hk. rewrite ETbl_pure. xapply~ ETblRaw_get_spec. Qed.

(* More precise spec for [ETbl.get]. If relevant, should be a lemma *)
(* In practice here we do not need the extra precision. *)
(*
Axiom ETbl_get_spec_precise : forall A a R t (k:entry) M `{Inhab A} `{Inhab a},
  k \indom M ->
  app ETbl_ml.get [t k]
    PRE (@ETbl A a R M t)
    POST (fun (V:A) => Hexists (v: a) (M1: map entry a) (M2: map a A),
      @ETbl a a Id M1 t \*
      v ~> R V \*
      Group R (M2 \-- v) \*
      \[ M = map_compose M2 M1
         /\ codom M1 = dom M2
         /\ binds M2 v V
         /\ binds M1 k v
      ]).
*)

Axiom ETbl_mem_spec : forall A a R t k M,
  app ETbl_ml.mem [t k]
    PRE (@ETbl A a R M t)
    POST (fun (b:bool) => @ETbl A a R M t \* \[ b = isTrue (k \indom M) ]).

(* Definition ETbl_fold_permitted {A} (M: map entry A) (l: list entry) := *)
(*   Forall (fun x => x \indom M) l. *)

(* Definition ETbl_fold_complete {A} (M: map entry A) (l: list entry) := *)
(*   forall x, x \indom M -> mem x l. *)

(* Axiom ETbl_fold_spec : forall A a R M B I, *)
(*   Fold ETbl_ml.fold *)
(*     (@cca_normal entry B) *)
(*     (ETbl_fold_permitted M) (ETbl_fold_complete M) I *)
(*     (* [ETbl.fold] requires and preserves this: *) *)
(*     (fun t => @ETbl A a R M t) *)
(*     (* [f] does not have access to the table: *) *)
(*     (fun t => \[]). *)

Axiom ETbl_keys_spec : forall A a R t M,
  app ETbl_ml.keys [t]
    INV (@ETbl A a R M t)
    POST (fun (xs: list entry) => \[ noduplicates xs /\ to_set xs = dom M ]).

End ETblSpecs.

Require Import TLC.LibListSub.

(* TODO: move to CFML.Stdlib ? *)
Axiom fold_left_spec : forall A (l: list A) B (acc: B) I,
  Fold Simple_sparse_ml.fold_left
    (@cca_normal A B)
    (* permitted sequences of visited elements *)
    (fun visited => prefix visited l)
    (* complete sequences of visited elements *)
    (fun visited => visited = l)
    I (fun (_: list A) => \[]) (fun (_: list A) => \[]).

Hint Extern 1 (RegisterSpec Simple_sparse_ml.fold_left) =>
  Provide fold_left_spec.

(******************************************************************************)

(* Representation predicate for sets of entries, defined as a map from entries
   to unit *)

Definition ESet : set entry -> loc -> hprop :=
  fun S l => ETbl Id (const_on S tt) l.

(* Representation predicate for sets of entries, defined as lists (without
   duplicates). *)

Definition ESetL : set entry -> list entry -> hprop :=
  fun S L => \[ S = to_set L /\ noduplicates L ].

(******************************************************************************)

Definition node := Simple_sparse_ml.node_.
Notation "'mark'" := int (only parsing).

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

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
Opaque node entry.

Lemma get_fresh_mark_spec : forall g G L M I E,
  app get_fresh_mark [g]
    INV (g ~> GraphImpl G L M I E)
    POST (fun (m:mark) => \[ forall n, M n <> m ]).
Proof.
  (* introv. xcf. xunfold GraphImpl. xpull. intros. xgo. *)
  (* { intros. subst. specializes H n ___. math. } *)
  (* { intros. subst. specializes H n ___. math. } *)
Admitted.

Hint Extern 1 (RegisterSpec get_fresh_mark) => Provide get_fresh_mark_spec.

(* TODO: generalize to an equivalence relation on nodes *)
Lemma node_eq_spec : forall (x y: node),
  app node_eq [x y]
    PRE \[]
    POST \[= isTrue (x = y)].
Proof. xcf_go~. Qed.

Hint Extern 1 (RegisterSpec node_eq) => Provide node_eq_spec.

(* TODO: generalize to an equivalence relation on marks *)
Lemma mark_eq_spec : forall (m n: mark),
  app mark_eq [m n]
    PRE \[]
    POST \[= isTrue (m = n)].
Proof. xcf_go~. xpolymorphic_eq. Qed.

Hint Extern 1 (RegisterSpec mark_eq) => Provide mark_eq_spec.

Lemma get_mark_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app get_mark [g x]
    INV (g ~> GraphImpl G L M I E)
    POST \[= M x].
Admitted.

Hint Extern 1 (RegisterSpec get_mark) => Provide get_mark_spec.

Lemma set_mark_spec : forall g G L M I E (x: node) (m: mark),
  x \in nodes G ->
  app set_mark [g x m]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (_:unit) => g ~> GraphImpl G L (fupdate M x m) I E).
Admitted.

Hint Extern 1 (RegisterSpec set_mark) => Provide set_mark_spec.

Lemma get_level_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app get_level [g x]
    INV (g ~> GraphImpl G L M I E)
    POST \[= L x].
Admitted.

Hint Extern 1 (RegisterSpec get_level) => Provide get_level_spec.

Lemma set_level_spec : forall g G L M I E (x: node) (l: int),
  x \in nodes G ->
  app set_level [g x l]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (_:unit) => g ~> GraphImpl G (fupdate L x l) M I E).
Admitted.

Hint Extern 1 (RegisterSpec set_level) => Provide set_level_spec.

Lemma incoming_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app Simple_sparse_ml.incoming [g x]
    INV (g ~> GraphImpl G L M I E)
    POST (fun (xs: list node) => \[ noduplicates xs /\ to_set xs = I x ]).
Admitted.

Hint Extern 1 (RegisterSpec incoming) => Provide incoming_spec.

Lemma clear_incoming_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app clear_incoming [g x]
    PRE (g ~> GraphImpl G L M I E)
    POST (# g ~> GraphImpl G L M (fupdate I x \{}) E).
Admitted.

Hint Extern 1 (RegisterSpec clear_incoming) => Provide clear_incoming_spec.

(* TODO: bag instance for fupdate? to benefit from notation *)
Lemma add_incoming_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app add_incoming [g x y]
    PRE (g ~> GraphImpl G L M I E)
    POST (# g ~> GraphImpl G L M (fupdate I x (I x \u \{y})) E).
Admitted.

Hint Extern 1 (RegisterSpec add_incoming) => Provide add_incoming_spec.

Lemma set_incoming_singleton_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app set_incoming_singleton [g x y]
    PRE (g ~> GraphImpl G L M I E)
    POST (# g ~> GraphImpl G L M (fupdate I x \{y}) E).
Admitted.

Hint Extern 1 (RegisterSpec set_incoming_singleton) =>
  Provide set_incoming_singleton_spec.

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

(* Definition fold_outgoing_permitted G (x: node) (l: list node) := *)
(*   Forall (fun y => has_edge G x y) l. *)

(* Definition fold_outgoing_complete G (x: node) (l: list node) := *)
(*   forall y, has_edge G x y -> mem y l. *)

(* Lemma fold_outgoing_spec : forall G L M I E (f: func) x A Inv, *)
(*   Fold fold_outgoing *)
(*     (@cca_normal node A) *)
(*     (fold_outgoing_permitted G x) (fold_outgoing_complete G x) Inv *)
(*     (* [fold] requires and preserves this: *) *)
(*     (fun '(g, x') => g ~> GraphImpl G L M I E \* \[ x = x']) *)

Lemma outgoing_spec : forall g G L M I E (x: node),
  x \in nodes G ->
  app Simple_sparse_ml.outgoing [g x]
    INV (g ~> GraphImpl G L M I E)
    POST (fun (xs: list node) => \[ noduplicates xs /\ to_set xs = out_edges G x ]).
Proof.
  xcf. xunfold GraphImpl. xpull; intros Lr Mr Or Ir fresh_mark ?.
  xapps. admit. (* TODO *)
Qed.

Hint Extern 1 (RegisterSpec outgoing) => Provide outgoing_spec.

Lemma unsafe_add_edge_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app unsafe_add_edge [g x y]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (_:unit) => g ~> GraphImpl (G \+> (x, y)) L M I E).
Admitted.

Lemma check_edge_spec : forall g G L M I E (x y: node),
  x \in nodes G ->
  y \in nodes G ->
  app check_edge [g x y]
    INV (g ~> GraphImpl G L M I E)
    POST \[= has_edge G x y ].
Admitted.

(******************************************************************************)
(* Functional invariants *)

Opaque GraphImpl.

Import TLC.LibRelation.
Local Notation reachable := rtclosure.

(* todo: renommer en incoming_at_level ou incomingl ou incoming_lev... *)
Definition incoming_edge G L : binary node :=
  fun x y => has_edge G y x /\ L x = L y.

Hint Unfold incoming_edge : rel_crush.

(* todo: définition séparée pour acyclic *)
(* todo: dans TLCBuffer: injective sur les map *)
Record Inv G L I E : Prop := {
  Inv_acyclic :
    forall x,
    tclosure (has_edge G) x x ->
    False;
  Inv_pseudotopo :
    forall x y,
    has_edge G x y ->
    L x <= L y;
  Inv_levels :
    forall x, 1 <= L x;
  Inv_incoming :
    forall x y,
    y \in I x <-> incoming_edge G L x y;
  Inv_entries_domain :
    dom E = nodes G;
  Inv_entries_inj :
    forall x y,
    x \indom E -> y \indom E ->
    E[x] = E[y] ->
    x = y;
}.

(* alternatively, Inv_incoming could be "I = incoming G L", using the definition
   below. Which one is best? *)

(* Definition incoming G L (y: node): set node := *)
(*   \set{ x | has_edge G x y /\ L x = L y }. *)

Lemma Inv_incoming_in_dom : forall G L I E x,
  Inv G L I E ->
  foreach (fun y => y \in nodes G) (I x).
Proof.
  introv HInv. intros y Hy.
  forwards: Inv_incoming HInv x y.
  forwards: edges_in_nodes y x;
  repeat (match goal with H: _ |- _ => eapply H end; eauto).
Qed.

Lemma Inv_pseudotopo_reachable : forall G L I E x y,
  Inv G L I E ->
  reachable (has_edge G) x y ->
  L x <= L y.
Proof.
  intros. applys~ rtclosure_ind_l (has_edge G) (fun x y => L x <= L y).
  { math. }
  { intros. forwards~: Inv_pseudotopo. math. }
Qed.

(******************************************************************************)
(* The representation predicate for the whole graph with invariants. *)

Definition Graph G L M E (r: loc): hprop :=
  Hexists I,
  r ~> GraphImpl G L M I E
  \* \[ Inv G L I E ].


Lemma Graph_open : forall r G L M E,
  r ~> Graph G L M E ==>
  Hexists I, r ~> GraphImpl G L M I E \* \[ Inv G L I E ].
Proof. intros. xunfolds~ Graph. Qed.

Lemma Graph_close : forall r G L M I E,
  Inv G L I E ->
  r ~> GraphImpl G L M I E ==> r ~> Graph G L M E.
Proof. intros. xunfolds~ Graph. Qed.

Arguments Graph_close : clear implicits.
Hint Extern 1 (RegisterOpen (Graph _ _ _ _)) =>
  Provide Graph_open.
Hint Extern 1 (RegisterClose (GraphImpl _ _ _ _ _)) =>
  Provide Graph_close.

(******************************************************************************)

Definition src_marked M (m: mark) : binary node :=
  fun x y => M x = m.

Definition marked M (m: mark) : binary node :=
  fun x y => M x = m /\ M y = m.

Hint Unfold src_marked marked : rel_crush.

Lemma marked_incl_src_marked : forall M m,
  rel_incl (marked M m) (src_marked M m).
Proof. rel_crush. Qed.

Lemma marked_fupdate_covariant : forall M m x,
  rel_incl (marked M m) (marked (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, marked. intros. rewrite !fupdate_eq.
  unpack. repeat case_if~.
Qed.

Lemma src_marked_fupdate_covariant : forall M m x,
  rel_incl (src_marked M m) (src_marked (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, src_marked. intros. rewrite !fupdate_eq.
  unpack. repeat case_if~.
Qed.

Lemma reachable_marked_of_src_marked : forall M m x y,
  reachable (src_marked M m) x y ->
  M y = m ->
  reachable (marked M m) x y.
Proof.
  introv H Hy.
  applys rtclosure_ind_r
        (src_marked M m)
        (fun x y => M y = m -> reachable (marked M m) x y); auto.
  { intros. apply rtclosure_refl. }
  { intros y' x' z' ? Hpath Hedge ?. unfold src_marked in Hedge.
    specializes~ Hpath. applys~ rtclosure_r y'. unfolds~ marked. }
Qed.

(******************************************************************************)

Ltac auto_tilde ::= eauto with maths.

Definition push_with_fuel_post A (fuel fuel': int) (items stack stack': list A) :=
  let consumed := If fuel' = -1 then fuel else fuel - fuel' in
  (fuel' = -1 -> consumed < length items) /\
  (fuel' <> -1 -> consumed = length items) /\
  stack' = rev (take consumed items) ++ stack /\
  -1 <= fuel' <= fuel.

Lemma push_with_fuel_item_conservation : forall A fuel fuel' (items stack stack': list A),
  push_with_fuel_post fuel fuel' items stack stack' ->
  fuel' + length stack' <= fuel + length stack .
Proof.
  introv Post. destruct Post as (Hconsumed1 & Hconsumed2 & Hstack' & Hfuel').
  rewrite Hstack'. rew_listx. case_if~.
  { subst fuel'. rewrite~ length_take.
    { math_lia. }
    { forwards~: Hconsumed1. } }
  { rewrite~ length_take. math_lia. forwards~: Hconsumed2. }
Qed.

Lemma push_with_fuel_spec : forall A (fuel: int) (items stack: list A),
  app push_with_fuel [fuel items stack]
    PRE \[ -1 <= fuel ]
    POST (fun '(stack', fuel') =>
      \[ push_with_fuel_post fuel fuel' items stack stack' ]).
Proof.
  intros A fuel. induction_wf IH: (downto (-1)) fuel. intros items stack.
  xpull; intros Hfuel. xcf. xmatch_no_intros.
  { intros ->. xrets. splits~.
    { intros ->. case_if~. }
    { intros. case_if~. rew_list~. }
    rew_listx~. }
  { intros x xs ->. xif as Cfuel.
    { xapp~. intros [stack' fuel'].
      hpull as (Hconsumed1' & Hconsumed2' & Hstack' & Hfuel'). hsimpl. splits~.
      { intros ->. case_if~. rew_list~. forwards~: Hconsumed1'. }
      { intros. case_if~. rew_list~. forwards~: Hconsumed2'. }
      { rewrite Hstack'.
        match goal with
          |- rev (take ?x _) ++ _ = rev (take ?y _) ++ _ =>
          assert (y = x+1) as -> by case_if~; rew_listx~
        end.
        case_if~. } }
    { xrets. unfold push_with_fuel_post. case_if~. splits~.
      intros _. rew_list~. rewrite~ take_neg. } }
Qed.

Hint Extern 1 (RegisterSpec push_with_fuel) => Provide push_with_fuel_spec.

Definition fuel_stack_measure : (int * list node) -> nat :=
  fun '(fuel, stack) =>
    Z.to_nat (fuel + 1 + length stack).

(* Ad-hoc Helper *)
Ltac fuel_stack_measure :=
  unfold measure, fuel_stack_measure;
  rew_list; autorewrite with rew_nat_comp; (* ... *)
  apply~ Z2Nat.inj_lt.

Definition incoming_marked G L M m : binary node :=
  inter (incoming_edge G L) (marked M m).

Definition incoming_src_marked G L M m : binary node :=
  inter (incoming_edge G L) (src_marked M m).

Hint Unfold incoming_marked incoming_src_marked : rel_crush.

Lemma incoming_marked_incl_incoming_src_marked : forall G L M m,
  rel_incl (incoming_marked G L M m) (incoming_src_marked G L M m).
Proof.
  unfold rel_incl, incoming_marked, incoming_src_marked, inter.
  intros. unpack. splits~. apply~ marked_incl_src_marked.
  (* FIXME too low level *)
Qed.

Lemma incoming_marked_fupdate_covariant : forall G L M m x,
  rel_incl (incoming_marked G L M m) (incoming_marked G L (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, incoming_marked, inter. intros; unpack.
  splits~. applys~ marked_fupdate_covariant.
Qed.

Lemma incoming_src_marked_fupdate_covariant : forall G L M m x,
  rel_incl (incoming_src_marked G L M m) (incoming_src_marked G L (fupdate M x m) m).
Proof.
  intros. unfold rel_incl, incoming_src_marked, inter. intros; unpack.
  splits~. applys~ src_marked_fupdate_covariant.
Qed.

Lemma reachable_incoming_marked_of_incoming_src_marked : forall G L M m x y,
  reachable (incoming_src_marked G L M m) x y ->
  M y = m ->
  reachable (incoming_marked G L M m) x y.
Proof.
Admitted.

Lemma reachable_incoming_level : forall G L x y,
  reachable (incoming_edge G L) x y ->
  L x = L y.
Admitted.

Hint Resolve
     incoming_marked_fupdate_covariant
     incoming_src_marked_fupdate_covariant.

Ltac fupdate_case :=
  rewrite fupdate_eq; case_if~.

Ltac fupdate_case_in H :=
  rewrite fupdate_eq in H; case_if~.

(* todo: utiliser downto au lieu de la mesure dans nat *)
Lemma visit_backward_spec :
  forall (g: loc) G L M I E,
  forall (root target: node) (m: mark) (fuel: int) (stack: list node),
    -1 <= fuel ->
    target \in nodes G ->
    Forall (fun n => n \in nodes G) stack ->
    Inv G L I E ->
    Forall (fun x => reachable (incoming_src_marked G L M m) root x) stack ->
    (forall x, M x = m -> reachable (incoming_marked G L M m) root x) ->
    (forall x y,
        0 <= fuel ->
        M x = m ->
        (incoming_edge G L) x y ->
        mem y stack \/ M y = m) ->
    (mem root stack \/ M root = m) ->
    M target <> m ->
    app visit_backward [g target m fuel stack]
      PRE (g ~> GraphImpl G L M I E)
      POST (fun (res: visit_backward_result_) =>
        Hexists M',
          g ~> GraphImpl G L M' I E \*
          \[ (forall x, M' x = m -> reachable (incoming_marked G L M' m) root x) /\
             M' target <> m /\
             match res with
             | VB_Found =>
               reachable (incoming_src_marked G L M' m) root target
             | VB_Complete =>
               forall x, reachable (incoming_edge G L) root x -> M' x = m
             | VB_Timeout =>
               True
             end
          ]
      ).
Proof.
  introv. sets_eq p: (fuel, stack). gen M fuel stack.
  induction_wf IH: (measure fuel_stack_measure) p.
  introv ? Hfuel Htarget Hstack HInv Hstack_reachable Hmarked_reachable.
  introv Hmarked_next Hroot.
  subst p.
  xcf. xmatch_no_intros.
  { clear IH.
    intros ->. xrets. xif. xrets~. xrets~.
    intros. splits~. intros.
    pose proof (@rtclosure_ind_r _ (incoming_edge G L) (fun x y => M x = m -> M y = m))
      as HInd.
    apply HInd with (x := root); auto.
    { introv ? HH ? ?. specializes HH; auto.
      forwards: Hmarked_next y z; auto. math.
      rewrite mem_nil_eq in *. tauto. }

    destruct Hroot; [false|auto]. forwards~: mem_nil_inv.
  }
  { intros x stack' ->. fold node_ in *. fold node in *. (*??*) xcleanpat.
    rew_listx in Hstack. rew_listx in Hstack_reachable. unpack.
    xapps. xif.
    { xrets~. }
    { xapps~. xapps. xif.
      { xapp~. (* Tail-recursive call *)
        { fuel_stack_measure. }
        { intros. forwards~ [|]: Hmarked_next. forwards~ [|]: mem_cons_inv.
          subst~. }
        { destruct Hroot as [Hroot|Hroot].
          { rew_listx in Hroot. destruct~ Hroot. subst root. right~. }
          { right~. } } }

      { xapp~. xapp~ as node_incoming. intros [incoming_nodup Hincoming].
        xapp~ as [stack'' fuel']. intros push_post.
        xmatch.

        (* Tail-recursive call. *)
        xapp~; clear IH.
        { forwards~: push_with_fuel_item_conservation.
          destruct push_post. fuel_stack_measure. }
        { destruct~ push_post. }
        { destruct push_post as (_ & _ & -> & _). rew_listx. splits~.
          apply Forall_take. rewrite <-Forall_eq_foreach_to_set, Hincoming.
          applys~ Inv_incoming_in_dom. }

        (* nodes in the stack are reachable through marked nodes *)
        { destruct push_post as (_&_&->&_). rew_listx.
          split.
          { (* this is true for successors of x... *)
            rewrite Forall_eq_forall_mem; intros z Hz.
            apply rtclosure_r with x. { applys~ covariant_rtclosure. }
            unfold incoming_src_marked, inter, reverse, src_marked.
            splits; auto using fupdate_same. applys~ Inv_incoming.
            forwards~: mem_take. rewrite <-Hincoming. rewrites~ <-mem_to_set. }
          { (* ...and also still true for stack' *)
            applys~ Forall_pred_incl. forwards~: covariant_rtclosure. } }

        (* all marked nodes are reachable through marked nodes *)
        { intros z Hz.
          tests: (z = x); rewrite fupdate_eq in Hz; case_if~.
          { apply reachable_incoming_marked_of_incoming_src_marked.
            2: { apply fupdate_same. }
            applys~ covariant_rtclosure. }
          { applys~ covariant_rtclosure. } }

        (* all marked nodes have successors that are either marked or in the stack *)
        { intros z y Hnotimeout Hz_marked Hnext.
          tests: (z = x).
          { left. destruct push_post as (?&HH&->&?). rew_listx. left.
            rewrite take_ge; swap 1 2. { case_if~. forwards~: HH. }
            rewrite mem_to_set. rewrite Hincoming. rewrite~ Inv_incoming. }

          tests: (y = x).
          { right. rewrite~ fupdate_same. }

          rewrite~ fupdate_neq in Hz_marked.
          forwards~ Hz_next: Hmarked_next z y.
          { destruct~ push_post as (?&?&?&?). }

          rewrite~ fupdate_neq. destruct~ Hz_next as [Hz_next|].
          forwards~ [|]: mem_cons_inv Hz_next.
          { false~. }
          { left. destruct push_post as (_&_&->&_). rew_listx~. } }

        (* root is marked or in the stack *)
        { destruct Hroot as [Hroot|Hroot].
          { rew_listx in Hroot. destruct Hroot as [Hroot|Hroot].
            { subst root. right. rewrite~ fupdate_same. }
            { left. destruct push_post as (_&_&->&_). rew_listx.
              tauto. } }
          { right. rewrite fupdate_eq. case_if~. } }

        (* target is still not marked *)
        { rewrite~ fupdate_neq. }
    } } }
Qed.

Hint Extern 1 (RegisterSpec visit_backward) => Provide visit_backward_spec.

Lemma reachable_same_level : forall G L I E,
  Inv G L I E ->
  forall x y,
  reachable (has_edge G) x y ->
  L x = L y ->
  reachable (incoming_edge G L) y x.
Proof.
  intros G L I E HInv x0 y0 ? ?.
  (* todo: induction using rtclosure_ind_l. pour nommer: pose mark/gen until mark *)
  forwards Ind:
       (@rtclosure_ind_l
          _ (reverse (has_edge G))
          (fun x y =>
             L x = L y ->
             rtclosure (incoming_edge G L) x y)).
  { intros. apply rtclosure_refl. }
  { intros y x z Hedge_xy Hreachable_yz Hreachable_yz_level Hlevel_xz.
    assert (L y = L x).
    { forwards~: Inv_pseudotopo Hedge_xy.
      rewrite <-rtclosure_reverse in Hreachable_yz.
      forwards~: Inv_pseudotopo_reachable Hreachable_yz. }
    applys~ rtclosure_l y. unfolds~ incoming_edge. }

  { rewrite <-rtclosure_reverse. eassumption. }
  { auto. }
Qed.

Lemma exploit_reachable_incoming_marked : forall G L M m v x,
  M x = m ->
  reachable (incoming_marked G L M m) v x ->
  L x = L v /\ reachable (has_edge G) x v.
Proof.
  introv Hmarked. intros. forwards~: Hmarked. splits.
  { symmetry. applys reachable_incoming_level G.
    applys~ covariant_rtclosure. rel_crush. }
  { apply use_path_reverse. applys~ covariant_rtclosure. rel_crush. }
Qed.

Lemma backward_traversal_spec :
  forall (g: loc) G L M E (v w: node),
  v \in nodes G ->
  w \in nodes G ->
  L w <= L v ->
  app backward_traversal [g v w]
    PRE (g ~> Graph G L M E)
    POST (fun (res: backward_traversal_result_) =>
      Hexists M',
        g ~> Graph G L M' E \*
        \[ match res with
           | B_Found => reachable (has_edge G) w v
           | B_Done => L v = L w /\ ~ reachable (has_edge G) w v
           | B_Continue new_w_level visited_mark =>
             (forall x,
                 M' x = visited_mark ->
                 L x = L v /\ reachable (has_edge G) x v)
             /\
             ((new_w_level = L v /\
               forall x,
                 (L x = L v /\ reachable (has_edge G) x v) ->
                 M' x = visited_mark)
              \/
              (new_w_level = L v + 1))
           end
        ]
    ).
Proof.
  introv Hv Hw Hlevels. xcf. xopen g. xpull. intros I HInv.
  xapp as freshmark. intros Hfreshmark.
  xapps~.
  xapp~ as visit_res.
  { forwards~: Inv_levels HInv v. }
  { rew_listx~. }
  { rew_listx. splits~. apply refl_rtclosure. }
  { intros. false~. }
  { intros x y ? ? ?. false~. }
  intros M' (Hmarked & Hw_nomark & Hres). xmatch.
  { (* visit_res = VB_Found *)
    xclose~ g. xrets.
    unfold incoming_marked in *.
    forwards~ [HH _]: rtclosure_inter.
    apply use_path_reverse. eapply covariant_rtclosure; [| apply HH].
    rel_crush. }
  { (* visit_res = VB_Timeout *)
    xcleanpat. xclose~ g. xrets~. splits~.
    intros. applys~ exploit_reachable_incoming_marked. }
  { (* visit_res = VB_Complete *)
    xcleanpat. xapps~. xrets. xif.
    { (* L w = L v *)
      xclose~ g. xrets~. splits~.
      intro Hpath. forwards~: prove_path_reverse Hpath. forwards~: Hres.
      applys~ reachable_same_level. }
    { (* L w <> L v *)
      xclose~ g. xrets~. splits~.
      { intros. applys~ exploit_reachable_incoming_marked. }
      { left. splits~. intros; unpack. forwards~: reachable_same_level. } } }
Qed.

Hint Extern 1 (RegisterSpec backward_traversal) => Provide backward_traversal_spec.

Definition nodes_at G L (l: int): set node :=
  \set{ x \in nodes G | L x = l }.

Lemma finite_nodes_at : forall G L l, finite (nodes_at G L l).
Proof.
  eauto using finite_incl, comprehension_incl, finite_graph.
Qed.

Definition nodes_below G L (l: int): set node :=
  \set{ x \in nodes G | L x < l }.

Lemma finite_nodes_below : forall G L l, finite (nodes_below G L l).
Proof.
  eauto using finite_incl, comprehension_incl, finite_graph.
Qed.

Definition pseudotopo L : binary node :=
  fun x y => L x <= L y.

Definition pseudotopo_edge G L : binary node :=
  inter (has_edge G) (pseudotopo L).

(* \notin existe déjà *)
Definition notin (l: list node): binary node :=
  fun x y => ~ mem x l /\ ~ mem y l.

Definition pseudotopo_edge_notin G L l : binary node :=
  inter (pseudotopo_edge G L) (notin l).

Definition edge_notin G l : binary node :=
  inter (has_edge G) (notin l).

Hint Unfold
  pseudotopo pseudotopo_edge notin
  pseudotopo_edge_notin
  edge_notin : rel_crush.

Lemma edge_notin_nil G : edge_notin G nil = has_edge G.
Proof.
  extens. intros. autounfold with rel_crush. rew_listx. tauto.
Qed.

Lemma pseudotopo_edge_notin_nil G L :
  pseudotopo_edge_notin G L nil = pseudotopo_edge G L.
Proof.
  extens. intros. repeat autounfold with rel_crush. rew_listx. tauto.
Qed.

(* Lemma pseudotopo_edge_has_edge G L : *)
(*   rel_incl (pseudotopo_edge G L) (has_edge G). *)
(* Proof. rel_crush. Qed. *)

(* Hint Resolve pseudotopo_edge_has_edge. *)

Tactic Notation "on" constr(H) tactic(tac) :=
  tac H.

(* Workaround: coq-label does not seem to work as-is with clear *)
Tactic Notation "clear" constr(H) :=
  clear H.

Lemma edge_in_nodes_l : forall G x y, has_edge G x y -> x \in nodes G.
Proof. introv H. forwards: edges_in_nodes H. tauto. Qed.

Lemma edge_in_nodes_r : forall G x y, has_edge G x y -> y \in nodes G.
Proof. introv H. forwards: edges_in_nodes H. tauto. Qed.

Hint Resolve edge_in_nodes_l edge_in_nodes_r.

Definition nodes_stack_measure : (nat * int) -> nat :=
  fun '(nodes_below, stack_len) =>
    Z.to_nat (nodes_below + stack_len).

(* Ad-hoc Helper *)
Ltac nodes_stack_measure :=
  unfold measure, nodes_stack_measure;
  rew_list; autorewrite with rew_nat_comp; (* ... *)
  apply~ Z2Nat.inj_lt.

Ltac exploit H :=
  match goal with HH : _ |- _ => forwards: HH H end.

Ltac specw x :=
  match goal with HH : _ |- _ => specializes HH x end.

Definition diff {A B} (F1 F2 : A -> B) (P : A -> B -> B -> Prop) :=
  forall (x: A), F1 x = F2 x <-> P x (F1 x) (F2 x).

Definition visit_forward_spec :
  forall g G L M I E,
  forall (new_level: int) (visited_backward: mark) (stack: list node),
  Forall (fun x => x \in nodes G) stack ->
  Forall (fun x => L x = new_level) stack ->
  (forall_ x y \in nodes G,
    ~ mem x stack ->
    has_edge G x y ->
    L x <= L y) ->
  app visit_forward [g new_level visited_backward stack]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (res: forward_traversal_result_) =>
      Hexists L' I', g ~> GraphImpl G L' M I' E \*
      \[ (forall x,
           If L' x <> L x
           then L x < new_level /\ L' x = new_level
           else True)
         /\
         match res with
         | F_FoundPath => True
         | F_Done =>
           forall_ x y \in nodes G,
             has_edge G x y ->
             L' x <= L' y
             (* définition auxiliaire pour Inv_pseudotopo *)
         end ]).
Proof.
  introv. sets_eq p: (card (nodes_below G L new_level), length stack).
  gen L M I stack. induction_wf IH: (measure nodes_stack_measure) p.
  introv ?.
  subst p. xcf.
  xmatch_no_intros.
  { (* the stack is empty, we are done. *)
    intros ->. xret~. hsimpl. splits~.
    { intros. case_if~. }
    { intros x y; intros.
      forwards~: (\< forall_ _ _ \in nodes G, _ \>) x y; rew_listx. tauto. }
  }
  fold node in *. (* ?? *)
  xcleanpat. intros x stack' ->.
  rewrite Forall_cons_eq in *. unpack.
  xapps~. xapps~. xif as Is_marked.
  { (* we found a path to a marked node, we are done *)
    xret~. hsimpl. split~. intros; case_if~. }
  xapp~ as ys. intros [ys_nodup Hys].

  xfun as foldf. xlet as stack''.

  (* Loop invariant for fold *)
  xapp ys (fun (visited: list node) (acc: list node) =>
    Hexists L' I', g ~> GraphImpl G L' M I' E \*
    \[
      (forall x,
        If L' x <> L x
        then mem x visited /\ L x < new_level /\ L' x = new_level
        else True)
    ]
  ). exact nil.

  (* body of the loop *)
  { clear IH. unfold cca_normal.
    intros y ys' acc ?. xpull; intros L' I'; intros; unpack.

    (* TODO: move into separate lemmas? *)
    assert (has_edge G x y).
    { assert (mem y ys).
      { destruct (\< prefix _ ys \>). subst ys. rew_listx~. }
      rewrite <-in_set_st_eq. rewrite mem_to_set, Hys in *. assumption. }

    xapp. clear dependent foldf. xapps~. xrets.
    xif.
    { xapps~. xrets. intro z. rew_listx. specw z. case_if; tauto. }
    xif; swap 1 2.
    { xrets. intro z. rew_listx~. specw z; case_if; tauto. }
    xapps~. xapps~. xrets. intro z. specw z. rew_listx.
    case_if~. case_if~; unpack.
    { subst. splits~. fupdate_case. }
    { fupdate_case_in C1. subst. splits~. apply fupdate_same. }
  }

  (* Loop precondition *)
  { intro. case_if~. }

  (* The rest of the program *)
  clear dependent foldf.
  xpull; intros res L' I'; intros; unpack; subst. xapp~; clear IH.
  { nodes_stack_measure. admit. (* ok *) }
  { admit. }
  { admit. }
  { admit.  }

  intro res. hpull as L'' I''. intros. hsimpl. unpack; splits~.
  intros z. repeat specw z. repeat case_if~.

  (* (* Loop invariant for fold *) *)
  (* xapp ys (fun (visited: list node) (acc: list node) => *)
  (*   Hexists L' I', g ~> GraphImpl G L' M I' E \* *)
  (*   \[ (L', acc) = *)
  (*      LibList.fold_left (fun y '(L', acc) => *)
  (*        If L' y < new_level then *)
  (*          (fupdate L' y new_level, y :: acc) *)
  (*        else *)
  (*          (L', acc) *)
  (*      ) (L, stack') visited *)
  (*   ] *)
  (* ). *)
  (* { exact nil. } *)

  (* Body of the loop *)
  (* { clear IH. unfold cca_normal. *)
  (*   intros y ys' acc [n Hys']. xpull; intros L' I'; intros. *)
  (*   on (\< (_,_) = _ \>) (fun H => rewrite fold_left_last, <-H; clear H). *)

  (*   (* TODO: move into separate lemmas? *) *)
  (*   assert (has_edge G x y). *)
  (*   { assert (mem y ys). *)
  (*     { eapply mem_take. rewrite <-Hys'. rew_listx~. } *)
  (*     rewrite <-in_set_st_eq. rewrite mem_to_set, Hys in *. assumption. } *)

  (*   xapp. clear dependent foldf. xapps~. xrets. *)
  (*   xif. { xapps~. xrets~. case_if~. false~. } *)
  (*   xif; swap 1 2. { xrets. case_if~. } *)
  (*   xapps~. xapps~. xrets. case_if~. *)
  (* } *)

  (* Loop precondition *)
  (* { rew_listx~. } *)

  (* The rest of the program *)
  (* clear dependent foldf. *)
  (* xpull; intros res L' I'; intros; unpack; subst. xapp~; clear IH. *)
  (* { nodes_stack_measure. admit. (* ok *) } *)
  (* { admit. (* ok *) } *)
  (* { admit. (* ok *) } *)
  (* { admit. (* should be ok-hard *) } *)

  (* intro res. hpull as L'' I''. intros. destruct~ res; hsimpl~. *)
  (* unpack. splits~. intros. rewrite <-(\<< _ <= _ \>>). *)
  (* admit. (* ok *) *)
Qed.

Definition forward_traversal_spec :
  forall g G L M E (w: node) (new_w_level: int) (visited_backward: mark),
  w \in nodes G ->
  L w < new_w_level ->
  app forward_traversal [g w new_w_level visited_backward]
    PRE (g ~> Graph G L M E)
    POST (fun (res: forward_traversal_result_) =>
      match res with
      | F_FoundPath => Hexists L' I', g ~> GraphImpl G L' M I' E
      | F_Done => Hexists L', g ~> Graph G L' M E
      end).
Proof.
  intros. xcf. xopen g. xpull; intros I HInv.
  xapp~. xapp~.
  xapp_spec visit_forward_spec.
  { rew_listx~. }
  { rew_listx~. splits~. rewrite~ fupdate_same. }
  { intros x y; intros. admit.
    (* Should be ok-hard; "by induction" from Inv_levels *)
  }

  intros res. hpull as L' I'. intros. destruct res; unpack.
  { hsimpl. }
  { xclose~ g.
    (* Prove [Inv] on the updated graph. *)
    constructors.
    { applys~ Inv_acyclic. }
    { (* the pseudotopological ordering has been restored *)
      intros. applys~ (\<< _ <= _ \>>). }
    { (* levels can only increase so they are still bigger than 1 *)
      intro x. repeat specw x. case_if~; unpack.
      - rewrites~ (>> Inv_levels w).
      - rewrite C. fupdate_case. rewrites~ (>> Inv_levels w). applys~ Inv_levels. }
    { (* incoming edges are valid *)
      admit. (* TODO *) }
    { applys~ Inv_entries_domain. }
    { applys~ Inv_entries_inj. } }
Qed.