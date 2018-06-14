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

Definition incoming_level G L : binary node :=
  fun x y => has_edge G y x /\ L y = L x.

Hint Unfold incoming_level : rel_crush.

(* todo: dans TLCBuffer: injective sur les map *)

(* todo: move *)
Definition acyclic G :=
    forall x,
    tclosure (has_edge G) x x ->
    False.

Record Inv G L I E : Prop := {
  Inv_acyclic :
    acyclic G;
  Inv_pseudotopo :
    forall x y,
    has_edge G x y ->
    L x <= L y;
  Inv_levels :
    forall x, 1 <= L x;
  Inv_incoming :
    forall x y,
    x \in I y <-> incoming_level G L y x;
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

Lemma Inv_incoming_extens : forall G L I E x y,
  Inv G L I E ->
  y \in I x ->
  incoming_level G L x y.
Proof.
  intros. rewrites~ <-(>> Inv_incoming).
Qed.

Lemma Inv_incoming_in_dom : forall G L I E x,
  Inv G L I E ->
  foreach (fun y => y \in nodes G) (I x).
Proof.
  introv HInv. intros y Hy.
  rewrites~ Inv_incoming in Hy.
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
  inter (incoming_level G L) (marked M m).

Definition incoming_src_marked G L M m : binary node :=
  inter (incoming_level G L) (src_marked M m).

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
  reachable (incoming_level G L) x y ->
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
        (incoming_level G L) x y ->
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
               forall x, reachable (incoming_level G L) root x -> M' x = m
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
    pose proof (@rtclosure_ind_r _ (incoming_level G L) (fun x y => M x = m -> M y = m))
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
            splits; auto using fupdate_same. applys~ Inv_incoming_extens.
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
            rewrite mem_to_set. rewrite Hincoming. rewrites~ (>>Inv_incoming). }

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
  reachable (incoming_level G L) y x.
Proof.
  intros G L I E HInv x0 y0 ? ?.
  (* todo: induction using rtclosure_ind_l. pour nommer: pose mark/gen until mark *)
  forwards Ind:
       (@rtclosure_ind_l
          _ (reverse (has_edge G))
          (fun x y =>
             L x = L y ->
             rtclosure (incoming_level G L) x y)).
  { intros. apply rtclosure_refl. }
  { intros y x z Hedge_xy Hreachable_yz Hreachable_yz_level Hlevel_xz.
    assert (L y = L x).
    { forwards~: Inv_pseudotopo Hedge_xy.
      rewrite <-rtclosure_reverse in Hreachable_yz.
      forwards~: Inv_pseudotopo_reachable Hreachable_yz. }
    applys~ rtclosure_l y. unfolds~ incoming_level. }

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
  extens. intros. repeat autounfold with rel_crush. rew_listx. tauto.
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

Definition diff {A B} (f g: A -> B) :=
  \set{ a : A | f a <> g a }.

Lemma diff_same : forall A B (f: A -> B),
  diff f f = \{}.
Proof.
  intros. unfold diff. rew_set. intros. rew_set. tauto.
Qed.

Lemma diff_fupdate_r : forall A B (f: A -> B) a b,
  diff f (fupdate f a b) = If f a = b then \{} else \{a}.
Proof.
  intros. unfold diff. rew_set. intros. rew_set.
  rewrite fupdate_eq. repeat case_if~; subst; splits~; rew_set; tauto.
Qed.

Lemma diff_trans : forall A B (f g h: A -> B),
  diff f h \c (diff f g \u diff g h).
Proof.
  intros. unfold diff. rew_set. intro. rew_set. intros.
  tests C: (f x = g x); auto. rewrite C in *; auto.
Qed.

Lemma fupdate_f_same : forall A B (f: A -> B) a b,
  f a = b ->
  fupdate f a b = f.
Proof.
  introv H. extens. intro. rewrite fupdate_eq. case_if~; subst. auto.
Qed.

Lemma foreach_incl : forall A (s s': set A) P P',
  s \c s' ->
  pred_incl P' P ->
  foreach P' s' ->
  foreach P s.
Proof.
  introv Sub I H. intros ? ?. rew_set in Sub. applys~ I.
Qed.

Lemma foreach_incl' : forall A (s s': set A) P,
  s \c s' ->
  foreach P s' ->
  foreach P s.
Proof.
  introv Sub H. intros ? ?. rew_set in Sub. applys~ H.
Qed.

(* Lemma diff_fupdate_r' : forall A B (f g: A -> B) a b, *)
(*   diff f (fupdate g a b) = If g a = b then diff f g else diff f g \u \{a}. *)
(* Proof. *)
(*   intros. case_if. *)
(*   - rewrite~ fupdate_f_same. *)
(*   - unfold diff. rew_set. intros. rew_set. *)
(*     splits; intros. *)
(*     + rewrite fupdate_eq in H. case_if~. *)
(*     + rewrite fupdate_eq. case_if~. 2: destruct~ H. *)
(*       destruct~ H. subst x. *)

(*     rewrite fupdate_eq. repeat case_if~; subst; splits~; rew_set; intros; auto. *)
(*   destruct H. *)

Fixpoint fupdate_block A B (f: A -> B) (l: list A) (b: B) :=
  match l with
  | nil => f
  | a :: ls => fupdate_block (fupdate f a b) ls b
  end.

Lemma fupdate_block_cons : forall A B (f: A -> B) (l: list A) (a:A) (b: B),
  fupdate_block f (a :: l) b = fupdate_block (fupdate f a b) l b.
Proof. reflexivity. Qed.

Lemma fupdate_block_eq : forall A B (f: A -> B) (l: list A) (b: B) (a: A),
  fupdate_block f l b a = If mem a l then b else f a.
Proof.
  intros ? ? ? ?. gen f. induction l; intros.
  { rew_listx~. case_if~. }
  { rewrite fupdate_block_cons. rewrite IHl.
    rew_listx. rewrite fupdate_eq. repeat case_if~; tauto. }
Qed.

Lemma fupdate_block_last : forall A B (f: A -> B) (l: list A) (b: B) (a: A),
  fupdate_block f (l & a) b = fupdate (fupdate_block f l b) a b.
Proof.
  intros ? ? ? ?. gen f. induction l; intros.
  { reflexivity. }
  { rewrite fupdate_block_cons. rewrite <-IHl. reflexivity. }
Qed.

Definition updateL (nodes: list node) (new_level: int) L :=
  fupdate_block L (filter (fun x => L x < new_level) nodes) new_level.

Lemma updateL_nil : forall new_level L,
  updateL nil new_level L = L.
Proof. auto. Qed.

Lemma updateL_eq : forall nodes new_level L x,
  updateL nodes new_level L x =
  If mem x nodes /\ L x < new_level then new_level else L x.
Proof.
  intros. unfold updateL.
  case_if; unpack.
  - rewrite fupdate_block_eq. case_if~. rew_listx in C. tauto.
  - rew_logic in C. rewrite fupdate_block_eq. case_if~.
    forwards~: mem_filter_inv. tauto.
Qed.

Lemma updateL_same : forall nodes new_level L x,
  ~ mem x nodes ->
  updateL nodes new_level L x = L x.
Proof.
  intros. rewrite updateL_eq; case_if~. tauto.
Qed.

Lemma updateL_last_eq : forall nodes new_level L x,
  updateL (nodes & x) new_level L =
  If L x < new_level
    then fupdate (updateL nodes new_level L) x new_level
    else updateL nodes new_level L.
Proof.
  intros. unfold updateL. rew_listx. case_if.
  - rewrite~ fupdate_block_last.
  - rew_listx~.
Qed.

Lemma updateL_last_same : forall nodes new_level L x,
  L x >= new_level ->
  updateL (nodes & x) new_level L = updateL nodes new_level L.
Proof.
  intros. rewrite updateL_last_eq. case_if~. false. math.
Qed.

Lemma updateL_last_upd : forall nodes new_level L x,
  L x < new_level ->
  updateL (nodes & x) new_level L = fupdate (updateL nodes new_level L) x new_level.
Proof.
  intros. rewrite updateL_last_eq. case_if~.
Qed.

Definition updateStack
  (nodes: list node) (new_level: int) L (stack: list node):
  list node
:=
  rev (filter (fun x => L x < new_level) nodes) ++ stack.

Lemma updateStack_last_eq : forall nodes new_level L stack x,
  updateStack (nodes & x) new_level L stack =
  If L x < new_level
    then x :: updateStack nodes new_level L stack
    else updateStack nodes new_level L stack.
Proof.
  intros. unfold updateStack. rew_listx. case_if; rew_listx~.
Qed.

Lemma updateStack_last_same : forall nodes new_level L stack x,
  L x >= new_level ->
  updateStack (nodes & x) new_level L stack = updateStack nodes new_level L stack.
Proof.
  intros. rewrite updateStack_last_eq. case_if~. false. math.
Qed.

Lemma updateStack_last_upd : forall nodes new_level L stack x,
  L x < new_level ->
  updateStack (nodes & x) new_level L stack = x :: updateStack nodes new_level L stack.
Proof.
  intros. rewrite updateStack_last_eq. case_if~.
Qed.

Definition fupdate_add A B (f: A -> set B) a b :=
  fupdate f a (f a \u \{b}).

Definition updateI
  (nodes: list node) (new_level: int) L (x: node) I :
  node -> set node
:=
  LibList.fold_left (fun y I =>
    If L y = new_level then fupdate_add I y x
    else If L y < new_level then fupdate I y \{x}
    else I) I nodes.

Lemma updateI_nil : forall new_level L x I,
  updateI nil new_level L x I = I.
Proof. auto. Qed.

Lemma updateI_cons : forall y nodes new_level L x I ,
  updateI (y :: nodes) new_level L x I =
  updateI nodes new_level L x
    (If L y = new_level then
       fupdate_add I y x
     else If L y < new_level then
       fupdate I y \{x}
     else I).
Proof. auto. Qed.

Lemma updateI_same : forall nodes new_level L x I y,
  ~ mem y nodes ->
  updateI nodes new_level L x I y = I y.
Admitted.

Lemma updateI_last_eq : forall nodes new_level L x y I,
  updateI (nodes & y) new_level L x I =
  If L y = new_level
  then fupdate_add (updateI nodes new_level L x I) y x
  else If L y < new_level then fupdate (updateI nodes new_level L x I) y \{x}
  else updateI nodes new_level L x I.
Proof.
  intros. unfold updateI at 1.
  rewrite fold_left_last. reflexivity.
Qed.

Lemma updateI_last_same : forall nodes new_level L x y I,
  L y > new_level ->
  updateI (nodes & y) new_level L x I = updateI nodes new_level L x I.
Proof.
  intros. rewrite updateI_last_eq. repeat case_if~; false; math.
Qed.

Lemma updateI_last_upd_samelevel : forall nodes new_level L x y I,
  L y = new_level ->
  updateI (nodes & y) new_level L x I =
  fupdate_add (updateI nodes new_level L x I) y x.
Proof.
  intros. rewrite updateI_last_eq. repeat case_if~; false; math.
Qed.

Lemma updateI_last_upd_lowerlevel : forall nodes new_level L x y I,
  L y < new_level ->
  updateI (nodes & y) new_level L x I =
  fupdate (updateI nodes new_level L x I) y \{x}.
Proof.
  intros. rewrite updateI_last_eq. repeat case_if~; false; math.
Qed.

Lemma updateI_eq : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  updateI nodes new_level L x I y =
  If L y = new_level then
    I y \u \{x}
  else If L y < new_level then
    \{x}
  else
    I y.
Admitted.

Lemma nodes_below_fupdate : forall G L x l,
  L x < l ->
  nodes_below G (fupdate L x l) l = nodes_below G L l \- \{x}.
Proof.
  intros. unfold nodes_below. rew_set. intro z.
  splits; intro; rew_set in *; unpack.
  - rewrite fupdate_eq in *. case_if~. false. math.
  - rewrite fupdate_eq. case_if~.
Qed.

Lemma nodes_below_updateL : forall G L nodes l,
  nodes_below G (updateL nodes l L) l =
  (nodes_below G L l) \- \set{ x | mem x nodes /\ L x < l }.
Proof.
  intros. unfold nodes_below. rew_set. intro x. rew_set.
  split; intros H; unpack.
  - rewrite updateL_eq in *. case_if~; unpack. false. math.
  - rew_logic in *. splits~. rewrite updateL_eq. case_if~. tauto.
Qed.

Lemma incl_split : forall A (s1 s2: set A),
  s1 \c s2 ->
  s2 = s1 \u (s2 \- s1).
Proof.
  intros. rew_set. intros. rew_set. splits; intros.
  - tests~: (x \in s1).
  - destruct~ (\< _ \/ _ \>).
    + eapply incl_inv; eassumption.
    + tauto.
Qed.

Lemma card_diff_incl : forall A (s1 s2: set A),
  finite s1 ->
  finite s2 ->
  s2 \c s1 ->
  card (s1 \- s2) = (card s1 - card s2)%nat.
Proof.
  intros.
  rewrite incl_split with (s1 := s2) (s2 := s1) at 2 by assumption.
  rewrite card_disjoint_union; auto using remove_disjoint, finite_remove.
  math.
Qed.

Lemma card_diff_incl' : forall A (s1 s2: set A),
  finite s1 ->
  finite s2 ->
  s2 \c s1 ->
  Z_of_nat (card (s1 \- s2)) = card s1 - card s2.
Admitted.

(* Lemma nodes_below_updateL : forall G L nodes l, *)
(*   card (nodes_below G (updateL nodes l L) l) = *)
(*   (card (nodes_below G L l) + LibList.length (filter (fun x => L x < l)%Z nodes))%nat. *)
(* Proof. *)
(*   intros. unfold nodes_below. *)
(*   f_equal. rew_set. intros. split; intros; rew_set in *; unpack. *)
(*   - rewrite updateL_eq in *. case_if~. *)
(*   - splits~. admit. rewrite updateL_eq. case_if~; unpack. *)

Lemma card_diff_single' : forall (A : Type) (E : set A) (x : A),
  finite E ->
  x \in E ->
  Z_of_nat (card (E \-- x)) = (card E) - 1.
Admitted.

Definition visit_forward_spec :
  forall g G L M I E,
  forall (new_level: int) (visited_backward: mark) (stack: list node),
  acyclic G ->
  noduplicates stack ->
  Forall (fun x => x \in nodes G) stack ->
  Forall (fun x => L x = new_level) stack ->
  (forall x y,
    has_edge G x y ->
    ~ mem x stack ->
    L x <= L y) ->
  (forall x y, y \in I x -> has_edge G y x) ->
  (forall x y,
     has_edge G x y ->
     If L x = new_level /\ L y < new_level then
       mem x stack
     else If L x = new_level /\ L y = new_level then
       (x \in I y <-> ~ mem x stack)
     else If L x <> new_level \/ L y > new_level then
       (x \in I y <-> L x = L y)
     else
       False) ->

  app visit_forward [g new_level visited_backward stack]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (res: forward_traversal_result_) =>
      Hexists L' I', g ~> GraphImpl G L' M I' E \*
      \[
        (forall x, L x <= L' x) /\
        match res with
         | F_FoundPath => True
         | F_Done =>
           (forall x y,
              has_edge G x y ->
              L' x <= L' y) /\
             (* todo: définition auxiliaire pour Inv_pseudotopo *)
           (forall x y,
            x \in I' y <-> incoming_level G L' y x)
         end ]).
Proof.
  introv. sets_eq p: (card (nodes_below G L new_level), length stack).
  gen L M I stack. induction_wf IH: (measure nodes_stack_measure) p; hide IH.
  introv ?.
  subst p. xcf.
  xmatch_no_intros.
  { (* the stack is empty, we are done. *)
    intros ->. xret~. hsimpl. splits~.
    { intros. applys~ (\<< L _ <= L _ \>>). rew_listx~. }
    { intros.
      on (\<< If _ then _ else _ \>>) (fun H => specializes H x y).
      splits; intros.
      { asserts~: (has_edge G x y).
        splits~. case_if~. rewrite mem_nil_eq in *. tauto.
        case_if~. case_if~. tauto. }
      { unfold incoming_level in *. unpack. rewrite mem_nil_eq in *.
        case_if~. case_if~. tauto. case_if~. tauto. } }
  }
  fold node in *. (* ?? *)
  xcleanpat. intros x stack' ->.
  rewrite Forall_cons_eq in *. unpack.
  xapps~. xapps~. xif as Is_marked.
  { (* we found a path to a marked node, we are done *)
    xret~. }
  xapp~ as ys. intros [ys_nodup Hys].

  xfun as foldf. xlet as stack''.

  (* Loop invariant for fold *)
  xapp ys (fun (visited: list node) (acc: list node) =>
    let L' := updateL visited new_level L in
    let I' := updateI visited new_level L x I in
    g ~> GraphImpl G L' M I' E \*
    \[ Forall (fun x => x \in nodes G) acc /\
       Forall (fun x => L' x = new_level) acc /\
       (forall x' y',
        has_edge G x' y' ->
        ~ mem x' acc ->
        x' <> x ->
        L' x' <= L' y') /\
       acc = updateStack visited new_level L stack' /\
       (card (nodes_below G L' new_level) + length acc <=
        card (nodes_below G L new_level) + length stack') /\
       (forall x' y', y' \in I' x' -> has_edge G y' x')
    ]
  ). exact nil.

  (* body of the loop *)
  { clear IH. unfold cca_normal.
    intros y ys' acc ?. xpull; intros I'; intros; unpack.

    (* TODO: move into separate lemmas? *)
    assert (has_edge G x y).
    { assert (mem y ys).
      { destruct (\< prefix _ ys \>). subst ys. rew_listx~. }
      rewrite <-in_set_st_eq. rewrite mem_to_set, Hys in *. assumption. }

    assert (~ mem y ys').
    { forwards~: noduplicates_prefix.
      admit. (* ok; todo *) }

    xapp. clear dependent foldf. xapps~. xrets.
    rewrite~ updateL_same. xif.
    { rewrite~ updateL_last_same.
      rewrite~ updateStack_last_same.
      rewrite~ updateI_last_upd_samelevel.
       xapps~. xrets. splits~.
       intros x' y'. unfold fupdate_add. rewrite fupdate_eq. case_if~. subst x'.
       rew_set. intros; branches; substs~. }
    xif; swap 1 2.
    { rewrite~ updateL_last_same.
      rewrite~ updateStack_last_same.
      rewrite~ updateI_last_same.
      xrets. splits~. }
    xapps~. xapps~.
    rewrite~ updateL_last_upd.
    rewrite~ updateStack_last_upd.
    rewrite~ updateI_last_upd_lowerlevel.
    xrets. splits.
    - rew_listx~.
    - rew_listx. fupdate_case. splits~.
      applys~ Forall_pred_incl. intros ? ?. fupdate_case.
    - intros x' y'. intros.
      on (\< ~ mem x' _ \>) (fun H => rew_listx in H; rew_logic in H; destruct H).
      fupdate_case. fupdate_case. subst y.
      rewrite~ (\<< updateL _ _ _ _ <= updateL _ _ _ _ \>>).
      rewrite updateL_eq. case_if~.
    - substs~.
    - rew_listx. subst acc.

      rewrite nodes_below_fupdate by rewrites~ updateL_same.
      rewrite nodes_below_updateL.
      rewrite card_diff_single'. ring_simplify.
      2: now auto using finite_remove, finite_nodes_below.
      all: swap 1 2.
      { rew_set. rew_logic. splits~. unfold nodes_below. rew_set. splits~. }
      rewrite card_diff_incl'.
      2: now auto using finite_nodes_below.
      2: { applys finite_of_list_covers ys'. intros ?. rew_set. tauto. }
      unfold updateStack. rew_list.
      cut (length (filter (fun x => L x < new_level) ys') <= card \set{x | mem x ys' /\ L x < new_level}). math.
      erewrite list_repr_inv_card. unfold length. reflexivity.
      split.
      { apply~ noduplicates_filter. admit. (* ok *) }
      { intros x'; intros. rew_listx. rew_set. tauto. }

      rew_set. intros x'. rew_set. unfold nodes_below. rew_set.
      intros; unpack. splits~. admit. (* ok *)

    - intros x' y'.
      rewrite fupdate_eq. case_if~. subst x'. rew_set. intros ->. auto.
  }

  (* Loop precondition *)
  { clear IH. clear dependent foldf.
    rewrite updateL_nil. splits~.
    - intros. applys~ (\<< L _ <= L _ \>>). rew_listx. tauto.
  }

  (* The end of the program *)
  clear dependent foldf.
  xpull; intros res I'; intros; unpack. subst res.
  (* Terminal recursive call: prove the recursive invariants *)
  xapp~; clear IH.
  { nodes_stack_measure. }
  { subst stack''. unfold updateStack.
    on (\< noduplicates (_ :: stack') \>) (fun H => inversion H). subst.
    apply~ noduplicates_app.
    { assert (HH: forall A (L: list A), noduplicates L -> noduplicates (rev L)) by admit.
      apply HH. clear HH.
      apply~ noduplicates_filter. }
    intros x'. rew_listx. intros; unpack.
    on (\< Forall (fun x' => L x' = L x) stack' \>) (fun H => forwards~: Forall_mem_inv H).
  }
  { intros x' y'. intros.
    tests: (x' <> x). now auto.
    assert (~ mem x ys).
    { intro. eapply (\< acyclic _ \>) with x. constructor.
      rewrite~ <-out_edges_has_edge. rewrite <-Hys. rewrite~ <-mem_to_set. }
    rewrites~ (>> updateL_same x).
    tests: (L y' < new_level).
    { assert (mem y' ys).
      { rewrite mem_to_set. rewrite Hys. rewrite~ out_edges_has_edge. }
      rewrite updateL_eq. case_if~. }
    rewrite updateL_eq. case_if~. }

  { assert (Hpreviouscase: forall x0 y : node,
               has_edge G x0 y ->
               ~ mem x0 stack'' -> updateL ys new_level L x0 <= updateL ys new_level L y)
           by admit.

    intros x' y'; intros.
    on (\<< If _ then _ else _ \>>)
       (fun H => specializes H x' y' __; rename H into Hlevels).
    rew_listx in Hlevels.
    case_if; unpack.
    { (* L' x' = new_level /\ L' y' < new_level -> mem x' stack'' *)
      absurds. intro. forwards~: Hpreviouscase. }

    rew_logic in C. case_if; unpack.
    { (* L' x' = new_level /\ L' y' = new_level *)
      clear C.
      repeat case_if in Hlevels; unpack.
      { (* L x' = new_level /\ L y' < new_level *)
        assert (mem y' ys).
        { on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite updateL_eq in H).
          case_if~; [| now false~]; unpack. auto. }
        rewrite~ updateI_eq. case_if; [ now false~ |]. case_if. rew_set.

        subst stack''. unfold updateStack. rew_listx. rew_logic.
        split; [| tauto]; intros ->. splits~. clears Hlevels C C0.
        intro. on (\< noduplicates (x :: stack') \>) (fun H => inversion~ H). }

      { (* L x' = new_level /\ L y' = new_level *)
        clear C. rew_logic in Hlevels.
        tests: (mem y' ys).
        { rewrite~ updateI_eq. case_if~. rew_set.
          subst stack''. unfold updateStack. rew_listx. rew_logic.
          on (\< noduplicates (x :: stack') \>) (fun H => inversion H). subst.
          split.
          { intros [|]. splits~. tauto. splits~. subst x'. tauto. }
          { intros; unpack. rewrite Hlevels. tests~: (x' = x). } }

        { rewrite~ updateI_same. rewrite Hlevels.
          subst stack''. unfold updateStack. rew_listx. rew_logic.
          splits; intros; unpack; [ now autos~ |]. splits~. intros ->.
          assert (mem y' ys) by admit. false. }
      }

      { (* L x' <> new_level \/ L y' > new_level *)
        clears C C0.
        branches; swap 1 2.
        { false. on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite updateL_eq in H).
          case_if~. }
        assert (L x' < new_level).
        { on (\< updateL _ _ _ x' = _ \>) (fun H => rewrite updateL_eq in H).
          case_if~. }
        assert (mem x' ys).
        { on (\< updateL _ _ _ x' = _ \>) (fun H => rewrite updateL_eq in H).
          case_if~; unpack; auto. }
        subst stack''. unfold updateStack. rew_listx. rew_logic.
        assert ((~ L x' < new_level) = False) as -> by (extens; tauto). rew_logic.
        assert ((~ mem x' ys) = False) as -> by (extens; tauto). rew_logic.
        rewrite <-Logic.neg_false.
        tests: (mem y' ys).
        { rewrite~ updateI_eq. case_if.
          { rew_set. rew_logic. rewrite Hlevels. splits~. tests~: (x' = x). }
          { case_if. { rew_set. tests~: (x' = x). } { rewrite Hlevels. math. } } }
        { rewrite~ updateI_same. rewrite Hlevels.
          on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite updateL_eq in H).
          case_if; unpack; [false|math]. } } }

    rew_logic in C0. case_if.
    { (* L' x' <> new_level \/ L' y' > new_level *)
      clears C C0.
      repeat case_if in Hlevels; unpack.
      { (* L x' = new_level /\ L y' < new_level *)
        branches.
        { false. on (\< updateL _ _ _ x' <> _ \>) (fun H => rewrite updateL_eq in H).
          case_if~. }
        false.
        on (\< updateL _ _ _ y' > _ \>) (fun H => rewrite updateL_eq in H).
        case_if~. }

      { (* L x' = new_level /\ L y' = new_level *)
        clear C.
        branches.
        { false. on (\< updateL _ _ _ x' <> _ \>) (fun H => rewrite updateL_eq in H).
          case_if~. }
        false.
        on (\< updateL _ _ _ y' > _ \>) (fun H => rewrite updateL_eq in H).
        case_if~. }

      { (* L x' <> new_level \/ L y' > new_level *)
        clears C C0.

        tests: (mem y' ys).
        { rewrite~ updateI_eq. case_if.
          { rew_set. rewrite Hlevels. rewrite !updateL_eq.
            rewrite !updateL_eq in C1.
            branches; branches; split; intros; repeat case_if~.
            rew_logic in *. branches; branches; now false~. }
          { case_if.
            { rew_set. rewrite !updateL_eq. rewrite !updateL_eq in C1.
              repeat branches; split; intros; repeat case_if~;
              rew_logic in *; unpack; repeat branches; now false~. }
            { rewrite Hlevels. clear Hlevels.
              rewrite !updateL_eq. rewrite !updateL_eq in C1.
              repeat branches; split; intros; repeat case_if~;
              rew_logic in *; unpack; repeat branches; now false~. }
          }
        }

        { rewrite~ updateI_same. rewrite Hlevels. clear Hlevels.
          rewrite updateL_same with (x := y'); auto.
          rewrite !updateL_eq in C1. rewrite updateL_eq.
           branches; branches; split; intros; repeat case_if~; case_if~. } } }

    { rew_logic in C1. (* ?? *) unpack.
      repeat ((branches; try now false); []). math. }
  }
  hpull as L'' I''. intros; unpack. hsimpl. splits~.
  intro z. rewrite <-(\<< _ <= L'' _ \>>).
  rewrite updateL_eq. case_if~.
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
  { applys~ Inv_acyclic. }
  { constructor. rew_listx~. constructor. }
  { rew_listx~. }
  { rew_listx~. splits~. rewrite~ fupdate_same. }
  { intros x y; intros.
    on (\< ~ mem _ _ \>) (fun H => rew_listx in H; rew_logic in H).
    fupdate_case. forwards~: Inv_pseudotopo. fupdate_case. substs~. }
  { intros x y. rewrite fupdate_eq. case_if.
    - rew_set; tauto.
    - intros. rewrites~ Inv_incoming in *. unfolds incoming_level. tauto. }
  { intros x y ?. rew_listx. rew_logic. rewrite !fupdate_eq.
    forwards~: Inv_pseudotopo x y.
    asserts HI: (x \in I y <-> L x = L y).
    { rewrites~ Inv_incoming. unfold incoming_level. tauto. }
    repeat case_if; rewrite ?HI in *; rew_logic in *; unpack; repeat branches; subst;
      first [ now auto | math ].
  }

  intros res. hpull as L' I'. intros. destruct res; unpack.
  { hsimpl. }
  { xclose~ g.
    (* Prove [Inv] on the updated graph. *)
    constructors.
    { applys~ Inv_acyclic. }
    { (* the pseudotopological ordering has been restored *)
      intros. applys~ (\<< L' _ <= L' _ \>>). }
    { (* levels can only increase so they are still bigger than 1 *)
      intro x. rewrite <-(\<< fupdate _ _ _ _ <= L' _ \>>).
      fupdate_case. rewrites~ (>> Inv_levels w). applys~ Inv_levels. }
    { (* incoming edges are valid *)
      auto. }
    { applys~ Inv_entries_domain. }
    { applys~ Inv_entries_inj. } }
Qed.