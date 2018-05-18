Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

Require Import TLC.LibMap TLC.LibSet TLC.LibFun.
Require Import TLCBuffer.
Require Import Graph.

Open Scope set_scope.
Open Scope graph_scope.

Definition entry := Simple_sparse_ml.Entry_ml.t_.

(******************************************************************************)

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

(* A table that _does not_ possesses its elements. *)
Parameter ETblRaw : forall {A: Type},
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

Hypothesis ETbl_create_spec : forall A a R,
  app ETbl_ml.create [tt]
    PRE \[]
    POST (fun tbl => @ETbl A a R empty tbl).

Hypothesis ETbl_set_spec : forall A a R t (k: entry) (v: a) (V: A) M,
  app ETbl_ml.set [t k v]
    PRE (ETbl R M t \* v ~> R V)
    POST (fun (_:unit) => ETbl R M[k:=V] t).

Hypothesis ETblRaw_get_spec : forall A t (k:entry) M `{Inhab A},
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
Hypothesis ETbl_get_spec_precise : forall A a R t (k:entry) M `{Inhab A} `{Inhab a},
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

Hypothesis ETbl_mem_spec : forall A a R t k M,
  app ETbl_ml.mem [t k]
    PRE (@ETbl A a R M t)
    POST (fun (b:bool) => @ETbl A a R M t \* \[ b = isTrue (k \indom M) ]).

(* TODO *)
(* NB: will only be used with a pure functional argument *)
(* Hypothesis ETbl_fold_spec *)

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
Notation "'level'" := int (only parsing).
Notation "'mark'" := int (only parsing).

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> level. (* levels *)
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

Definition outgoing G (x: node): set node :=
  \set{ y | (x, y) \in edges G }.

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
  Or ~> NodeData ESet G \{} (outgoing G) \*
  \[
     forall n, n \in nodes G -> M n < fresh_mark /\
     0 <= fresh_mark
  ].

(***********)
Opaque node entry.

Lemma get_fresh_mark_spec : forall g G L M I E,
  app get_fresh_mark [g]
    INV (g ~> GraphImpl G L M I E)
    POST (fun (m:mark) => \[ forall n, n \in nodes G -> M n <> m ]).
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

Lemma set_level_spec : forall g G L M I E (x: node) (l: level),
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
    POST \[= (x, y) \in edges G ].
Admitted.

(******)
Opaque GraphImpl.

Record Inv G L I E : Prop := {
  Inv_acyclic :
    forall x y,
    x <> y ->
    reachable G x y -> reachable G y x ->
    False;
  Inv_pseudotopo :
    forall x y,
    (x, y) \in edges G ->
    L x <= L y;
  Inv_levels :
    forall x, 1 <= L x;
  Inv_incoming :
    forall x y,
    x \in I y <-> ((x, y) \in edges G /\ L x = L y);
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
(*   \set{ x | (x, y) \in edges G /\ L x = L y }. *)

Lemma Inv_incoming_in_dom : forall G L I E x,
  Inv G L I E ->
  foreach (fun y => y \in nodes G) (I x).
Proof.
  introv HInv. intros y Hy.
  forwards: Inv_incoming HInv y.
  forwards: edges_in_nodes y x;
  repeat (match goal with H: _ |- _ => eapply H end; eauto).
Qed.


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

Require Import TLC.LibListZ TLC.LibWf TLC.LibIntTactics.

Ltac auto_tilde ::= eauto with maths.

Definition push_with_fuel_post A (fuel fuel': int) (items stack stack': list A) :=
  let consumed := Z.to_nat (If fuel' = -1 then fuel else fuel - fuel') in
  consumed <= LibList.length items /\
  stack' = rev (take consumed items) ++ stack /\
  -1 <= fuel' <= fuel.

Lemma push_with_fuel_item_conservation : forall A fuel fuel' items stack stack',
  @push_with_fuel_post A fuel fuel' items stack stack' ->
  fuel' + LibList.length stack' <= fuel + LibList.length stack .
Proof.
  introv Post. destruct Post as (Hconsumed & Hstack' & Hfuel').
  rewrite Hstack'. rew_listx. rewrite~ length_take. case_if as C.
  { subst fuel'. tests: (fuel = -1).
    { simpl. math. }
    { assert (0 <= fuel) by math. admit. } }
  { assert (0 <= fuel') by math. destruct Hfuel' as [_ Hfuel'].
    admit. }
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
    { case_if~. subst fuel. reflexivity. rewrite <-Zminus_diag_reverse. reflexivity. }
    { rew_listx~. } }
  { intros x xs ->. xif as Cfuel.
    { xapp~. hpull. (* r? *) destruct r as [stack' fuel']. simpl.
      hpull as (Hconsumed' & Hstack' & Hfuel'). hsimpl. splits~.
      { rew_list. case_if~.
        { subst fuel'. admit. }
        { admit. } }
      { rewrite Hstack'.
        match goal with
          |- rev (take (Z.to_nat ?x) _) ++ _ = rev (take (Z.to_nat ?y) _) ++ _ =>
          assert (y = Z.succ x) as -> by (case_if~);
          set (consumed := x)
        end.
        fold consumed in Hstack'.
        rewrite Z2Nat.inj_succ by (subst consumed; case_if~). rew_listx~. } }
    { xrets. unfold push_with_fuel_post. case_if~.
      assert (Z.to_nat fuel = 0%nat) as -> by admit. rew_list~. } }
Qed.

Hint Extern 1 (RegisterSpec push_with_fuel) => Provide push_with_fuel_spec.

Definition fuel_stack_measure : (int * list node) -> nat :=
  fun '(fuel, stack) =>
    Z.to_nat (fuel + 1 + LibList.length stack).

(* Ad-hoc Helper *)
Ltac fuel_stack_measure :=
  unfold measure, fuel_stack_measure;
  rew_list; autorewrite with rew_nat_comp; (* ... *)
  apply~ Z2Nat.inj_lt.

Lemma visit_backward_spec :
  forall (g: loc) G L M I E (target: node) (m: mark) (fuel: int) (stack: list node),
    -1 <= fuel ->
    target \in nodes G ->
    Forall (fun n => n \in nodes G) stack ->
    Inv G L I E ->
    app visit_backward [g target m fuel stack]
      PRE (g ~> GraphImpl G L M I E)
      POST (fun (res: visit_backward_result_) =>
        Hexists M', g ~> GraphImpl G L M' I E
      ).
Proof.
  introv. sets_eq p: (fuel, stack). gen M fuel stack.
  induction_wf IH: (measure fuel_stack_measure) p.
  introv ? Hfuel Htarget Hstack HInv. subst p.
  xcf. xmatch_no_intros.
  { intros ->. xrets. xif. xrets. xrets. }
  { intros x stack' ->. fold node_ in *. fold node in *. (*??*) clear C.
    xapps. xif.
    { xrets. }
    { rew_listx in Hstack; destruct Hstack as [? Hstack'].
      xapps~. xapps. xif.
      { xapp~. fuel_stack_measure. }
      { xapp~. xapp~ as node_incoming. intros [incoming_nodup Hincoming].
        xapp~ as res. destruct res as [stack'' fuel'].
        xpull. intros push_post. xmatch.
        xapp~.
        { forwards~: push_with_fuel_item_conservation.
          destruct push_post. fuel_stack_measure. }
        { destruct~ push_post. }
        { destruct push_post as (_ & -> & _). rew_listx. splits~.
          apply Forall_take. rewrite <-Forall_foreach_to_set, Hincoming.
          applys~ Inv_incoming_in_dom. } } } }
Qed.

Hint Extern 1 (RegisterSpec visit_backward) => Provide visit_backward_spec.

Lemma backward_traversal_spec :
  forall (g: loc) G L M E (v w: node),
  v \in nodes G ->
  w \in nodes G ->
  L w <= L v ->
  app backward_traversal [g v w]
    PRE (g ~> Graph G L M E)
    POST (fun (res: backward_traversal_result_) =>
      Hexists M', g ~> Graph G L M' E
    ).
Proof.
  introv Hv Hw Hlevels. xcf. xopen g. xpull. intros I HInv.
  xapp as freshmark. intros Hfreshmark.
  xapps~. xfun as is_marked.
  xapp~ as visit_res. { forwards~: Inv_levels HInv v. } { rew_listx~. }
  intros M'. xmatch.
  { xclose~ g. xrets. }
  { xclose~ g. xrets. }
  { xapps~. xrets. xif.
    { xclose~ g. xrets. }
    { xclose~ g. xassert. xrets~.
      xrets. } }
Qed.

Hint Extern 1 (RegisterSpec backward_traversal) => Provide backward_traversal_spec.
