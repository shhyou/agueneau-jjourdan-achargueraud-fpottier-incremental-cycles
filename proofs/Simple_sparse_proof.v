Set Implicit Arguments.
(* Load the CFML library. *)
Require Import CFML.CFLib.
(* Import CF specifications for Pervasives *)
Require Import CFML.Stdlib.Pervasives_proof.
(* Load the CF definitions. *)
Require Import Simple_sparse_ml.

From TLC Require Import
  LibSet LibFun LibListZ LibListSub
  LibWf LibIntTactics LibRelation.
Require Import TLCBuffer LibRelationExtra CFIteration LibTacticsExtra.
Require Import Graph.
Require Import Label.Plugin.

Require Import Entry.
Require Import GraphImpl.
Require Import GraphInv.

Open Scope set_scope.
Open Scope graph_scope.

Implicit Types x y z : node.
Implicit Types G : graph node.
Implicit Types L : node -> int. (* levels *)
Implicit Types M : node -> mark. (* marks *)
Implicit Types I : node -> set node. (* incoming nodes *)
Implicit Types E : map node entry.

Ltac auto_tilde ::= eauto with graph maths.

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

(* TODO: move to CFML.Stdlib ? *)
Axiom fold_left_spec : forall A (l: list A) B (acc: B) Inv,
  Fold Simple_sparse_ml.fold_left
    (@cca_normal A B)
    (* permitted sequences of visited elements *)
    (fun visited => prefix visited l)
    (* complete sequences of visited elements *)
    (fun visited => visited = l)
    Inv (fun (_: list A) => \[]) (fun (_: list A) => \[]).

Hint Extern 1 (RegisterSpec Simple_sparse_ml.fold_left) =>
  Provide fold_left_spec.

Axiom ifold_spec : forall A (l: list A) B (acc: B) Inv,
  InterruptibleFold Simple_sparse_ml.ifold
    (@ccai_normal A B)
    (* permitted sequences of visited elements *)
    (fun visited => prefix visited l)
    (* complete sequences of visited elements *)
    (fun visited => visited = l)
    Inv (fun (_: list A) => \[]) (fun (_: list A) => \[]).

Hint Extern 1 (RegisterSpec Simple_sparse_ml.ifold) =>
  Provide ifold_spec.

(******************************************************************************)

Definition incoming_marked G L M m : binary node :=
  inter (incoming_level G L) (marked M m).

Definition incoming_src_marked G L M m : binary node :=
  inter (incoming_level G L) (src_marked M m).

Hint Unfold incoming_marked incoming_src_marked : rel_crush.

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
  introv. pose ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
  - intros. apply rtclosure_refl.
  - intros y x z Rxy Eyz Ind Mz.
    unfold incoming_src_marked, inter, src_marked in Eyz. unpack.
    applys~ rtclosure_r y. unfolds~ incoming_marked, inter, marked.
Qed.

Lemma reachable_incoming_level : forall G L x y,
  reachable (incoming_level G L) x y ->
  L x = L y.
Proof.
  introv. pose ltac_mark; induction 1 using rtclosure_ind_l; gen_until_mark.
  - auto.
  - intros y x z Exy Ryz Lyz. unfold incoming_level in Exy. math.
Qed.

Hint Resolve
     incoming_marked_fupdate_covariant
     incoming_src_marked_fupdate_covariant.

Lemma incoming_level_of_mem_incoming_level : forall G L ys x y,
  to_set ys = incoming_level G L x -> mem y ys -> incoming_level G L x y.
Proof.
  introv HI M. rewrite mem_to_set, HI in M.
  apply M. (* sketchy *)
Qed.

Hint Resolve incoming_level_of_mem_incoming_level.

Lemma has_edge_of_incoming_level : forall G L x y,
  incoming_level G L x y -> has_edge G y x.
Proof.
  unfold incoming_level. tauto.
Qed.

Hint Resolve has_edge_of_incoming_level.

Lemma prefix_last_mem : forall x xs xs',
  prefix (xs' & x) xs ->
  mem x xs.
Proof.
  introv H. destruct H. subst xs. rew_listx~.
Qed.

Hint Resolve prefix_last_mem.

Record invb G L M (m: mark) (root target: node) (stack: list node) (W: set node) := {
  invb_root_node: root \in nodes G;
  invb_root: M root = m;

  invb_target_node: target \in nodes G;
  invb_target: M target <> m;

  invb_stack_node: Forall (fun x => x \in nodes G) stack;
  invb_stack: Forall (fun x => M x = m) stack;

  invb_marked_reachable: forall x,
    M x = m -> reachable (incoming_src_marked G L M m) root x;
  invb_marked_edges: forall x y,
    M x = m -> incoming_level G L x y ->
    mem x stack \/ M y = m \/ y \in W;
}.

Lemma invb_in_stack_node : forall G L M m root target x stack W,
  invb G L M m root target stack W ->
  mem x stack ->
  x \in nodes G.
Proof.
  introv HI HM. lets H: invb_stack_node HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_node.

Lemma invb_in_stack_marked : forall G L M m root target x stack W,
  invb G L M m root target stack W ->
  mem x stack ->
  M x = m.
Proof.
  introv HI HM. lets H: invb_stack HI.
  applys~ Forall_mem_inv H.
Qed.

Hint Resolve invb_in_stack_marked.

Lemma invb_W_weaken : forall G L M m root target stack W W',
  W \c W' ->
  invb G L M m root target stack W ->
  invb G L M m root target stack W'.
Proof.
  introv HW HI. constructor; try apply HI.
  intros x y ? ?. forwards~ Hedge: invb_marked_edges HI.
  rew_set in HW. specializes HW y. tauto.
Qed.

Definition without (continue: bool) (ys' ys: list node): set node :=
  if continue then
    \set{ y | mem y ys /\ ~ mem y ys' }
  else
    to_set ys.

Lemma without_false_incl : forall continue ys' ys'' ys,
  without continue ys' ys \c without false ys'' ys.
Proof.
  intros. unfold without. case_if.
  { rew_set. intro. rew_set. tauto. }
  { apply incl_refl. }
Qed.

Hint Resolve without_false_incl.

Lemma without_step : forall x ys' y ys,
  x <> y ->
  x \in without true ys' ys ->
  x \in without true (ys' & y) ys.
Proof.
  introv Hxy HW. unfold without in *. rew_set in *. rew_listx.
  rew_logic. tauto.
Qed.

Lemma without_everything : forall ys,
  without true ys ys = \{}.
Proof.
  intros. unfold without. rew_set. intro. rew_set. tauto.
Qed.

Lemma invb_stack_pop : forall G L M m root target x ys stack,
  to_set ys = incoming_level G L x ->
  invb G L M m root target (x :: stack) \{} ->
  invb G L M m root target stack (without true nil ys).
Proof.
  introv Hys HI. unfold without. lets HI': HI. destruct HI.
  rew_listx in *. unpack. constructor~.
  intros x' y ? ?. forwards~: invb_marked_edges0 x' y.
  rew_listx in *. repeat branches; try tauto.
  { subst x'. right. right. rew_set. rew_listx. splits~.
    rewrites mem_to_set. rewrite~ Hys. }
  { rew_set in *. false~. }
Qed.

Lemma invb_skip_marked : forall G L M m root target x ys' y ys stack,
  to_set ys = incoming_level G L x ->
  M y = m ->
  invb G L M m root target stack (without true ys' ys) ->
  invb G L M m root target stack (without true (ys' & y) ys).
Proof.
  introv Hys Hy HI. constructor; try apply HI.
  intros x' y' ? ?. forwards~: invb_marked_edges HI x' y'.
  repeat branches; try tauto.
  tests~: (y' = y); [].
  right. right. unfold without in *. rew_set in *. rew_listx in *.
  tauto.
Qed.

Lemma invb_mark : forall G L M m root target x ys' y ys stack,
  M x = m ->
  to_set ys = incoming_level G L x ->
  mem y ys ->
  y <> target ->
  invb G L M m root target stack (without true ys' ys) ->
  invb G L (fupdate M y m) m root target (y :: stack) (without true (ys' & y) ys).
Proof.
  introv Hx Hys Hy Hytarget HI.
  constructor; try fupdate_case; try apply HI.
  { rew_listx. splits~; try apply HI. }
  { rew_listx. splits; [ fupdate_case |].
    applys~ Forall_pred_incl (invb_stack HI). intros ? ?. fupdate_case. }
  { intros z Hz. fupdate_case_in Hz.
    { subst z.
      applys~ rtclosure_r x. now applys~ covariant_rtclosure HI.
      unfold incoming_src_marked, inter, src_marked. splits~. fupdate_case. }
    { applys~ covariant_rtclosure HI. } }
  { intros x' y' Hx' Hx'y'. rew_listx. fupdate_case_in Hx'.
    fupdate_case.
    forwards~: invb_marked_edges HI x' y'. repeat branches; try tauto.
    right. right. applys~ without_step. }
Qed.

Lemma invb_empty : forall G L M m root target,
  invb G L M m root target nil \{} ->
  forall x, reachable (incoming_level G L) root x -> M x = m.
Proof.
  introv HI.
  lets: ltac_mark. induction 1 using rtclosure_ind_r; gen_until_mark.
  - applys~ HI.
  - intros y z ? ? ?. lets Hedge: invb_marked_edges HI y z.
    rew_listx in Hedge. rew_set in Hedge. tauto.
Qed.

Lemma invb_init : forall G L M m root target,
  root \in nodes G ->
  target \in nodes G ->
  root <> target ->
  (forall x, M x = m <-> x = root) ->
  invb G L M m root target (root :: nil) \{}.
Proof.
  introv Hroot Htarget Hrt HM. constructors~.
  { rewrite~ HM. }
  { intro H. rewrite~ HM in H. }
  { rew_listx~. }
  { rew_listx. splits~. rewrite~ HM. }
  { intros x Hx. rewrite HM in Hx. subst x.
    apply rtclosure_refl. }
  { intros x y Hx Iy. rewrite HM in Hx. subst x. autos~. }
Qed.

Opaque without.

Lemma visit_backward_spec :
  forall (g: loc) G L M I E,
  forall (root target: node) (m: mark) (fuel: int) (stack: list node),
    0 <= fuel ->
    Inv G L I E ->
    invb G L M m root target stack \{} ->
    app visit_backward [g target m fuel stack]
      PRE (g ~> GraphImpl G L M I E)
      POST (fun (res: visit_backward_result_) =>
        Hexists M',
          g ~> GraphImpl G L M' I E \*
          \[ (forall x, M' x = m -> reachable (incoming_src_marked G L M' m) root x) /\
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
  introv. sets_eq measure: (fuel + length stack). gen M fuel stack.
  induction_wf IH: (downto (-1)) measure. hide IH.
  introv ? Hfuel HInv Hinvb.
  subst measure.
  xcf. xmatch_no_intros.
  { (* VB_Complete *)
    intros ->. xrets. splits~; try apply Hinvb. applys~ invb_empty. }

  intros x stack' ->.
  Transparent node. fold node in *. (*??*) Global Opaque node.
  xcleanpat. xapp~ as ys. intros [incoming_nodup Hincoming].
  rewrites~ (>> Inv_incoming) in Hincoming.
  xfun as ifoldf. hide Sifoldf. xlet as [[stack'' fuel'] continue].

  (* Loop invariant for ifold *)
  xapp ys (fun (ys': list node) '(stack'', fuel') (continue: bool) =>
    Hexists M', g ~> GraphImpl G L M' I E \*
    \[ invb G L M' m root target stack'' (without continue ys' ys) /\
       fuel' + length stack'' <= fuel + length stack' /\
       M' x = m /\
       if continue then (
         0 <= fuel'
       ) else (
         fuel' = -1 \/ (0 <= fuel' /\ mem target ys)
       ) ]
  ).
  exact (@nil node, 0). (* ? *)

  (* body of the loop *)
  { intros y ys' [stack'' fuel'] Hys.
    xpull. intros M' (Hinvb' & Hmeasure & Hx & Hfuel'). unfold ccai_normal. xapp.
    xmatch. xif.
    { assert (0 < fuel') by math. clear C.
      xrets. xapps. xif.
      { (* y = target *)
        subst y. xrets~. splits~. applys~ invb_W_weaken. }
      xapps~. xapps.
      xif.
      { (* M y = m *)
        xrets. splits~. applys~ invb_skip_marked. }
      { (* Mark y and add it to the stack *)
        xapps~. xrets. splits~.
        { applys~ invb_mark. }
        { rew_listx. math. }
        { fupdate_case. } } }
    { xrets. splits~. applys~ invb_W_weaken. } }

  (* entering the loop *)
  { splits~. applys~ invb_stack_pop. }

  (* the rest of the program *)
  xpull. intros ys' M' (Hinvb' & Hmeasure & Hx & Hacc) Hys'.
  xmatch. xif. xrets. xif.
  { (* VB_Timeout *)
    xrets. case_if~; []. splits~; apply Hinvb'. }
  { (* VB_Found *)
    xrets. case_if~; []. splits; try solve [apply Hinvb'].
    branches; [ false; math |]. unpack.
    applys rtclosure_r x. applys~ Hinvb'. unfolds~ incoming_src_marked, inter. }

  case_if~; []. subst ys'. rewrite~ without_everything in Hinvb'.
  (* Tail-recursive call *)
  xapp~. rew_list~.
Qed.

Hint Extern 1 (RegisterSpec visit_backward) => Provide visit_backward_spec.

Lemma reachable_same_level : forall G L I E x y,
  Inv G L I E ->
  reachable (has_edge G) x y ->
  L x = L y ->
  reachable (incoming_level G L) y x.
Proof.
  introv HInv H. apply prove_path_reverse in H. revert x y H.
  lets: ltac_mark. induction 1 using rtclosure_ind_l; gen_until_mark.
  { intros. apply rtclosure_refl. }
  { intros y x z Hedge_xy Hreachable_yz Hreachable_yz_level Hlevel_xz.
    assert (L y = L x).
    { forwards~: Inv_pseudotopo Hedge_xy.
      rewrite <-rtclosure_reverse in Hreachable_yz.
      forwards~: Inv_pseudotopo_reachable Hreachable_yz. }
    applys~ rtclosure_l y. unfolds~ incoming_level. }
Qed.

Lemma exploit_reachable_incoming_src_marked : forall G L M m v x,
  M x = m ->
  reachable (incoming_src_marked G L M m) v x ->
  L x = L v /\ reachable (has_edge G) x v.
Proof.
  introv Hmarked HR.
  apply reachable_incoming_marked_of_incoming_src_marked in HR; autos~.
  splits.
  { symmetry. applys reachable_incoming_level G.
    applys~ covariant_rtclosure. rel_crush. }
  { apply use_path_reverse. applys~ covariant_rtclosure. rel_crush. }
Qed.

Lemma backward_traversal_spec :
  forall (g: loc) G L M E (v w: node),
  v <> w ->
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
             ((L w < L v /\
               new_w_level = L v /\
               forall x,
                 (L x = L v /\ reachable (has_edge G) x v) ->
                 M' x = visited_mark)
              \/
              (new_w_level = L v + 1))
           end
        ]
    ).
Proof.
  introv Hvw Hv Hw Hlevels. xcf. xopen g. xpull. intros I HInv.
  xapp as freshmark. intros Hfreshmark.
  xapps~. xapps~.
  xapp~ as visit_res.
  { forwards~: Inv_levels HInv v. }
  { apply~ invb_init. intro x. fupdate_case. tauto.
    iff HH; now false~. }
  intros M' (Hmarked & Hw_nomark & Hres). xmatch.
  { (* visit_res = VB_Found *)
    xclose~ g. xrets.
    unfold incoming_marked in *.
    forwards~ [HH _]: rtclosure_inter.
    apply use_path_reverse. eapply covariant_rtclosure; [| apply HH].
    rel_crush. }
  { (* visit_res = VB_Timeout *)
    xcleanpat. xclose~ g. xrets~. splits~.
    intros. applys~ exploit_reachable_incoming_src_marked. }
  { (* visit_res = VB_Complete *)
    xcleanpat. xapps~. xrets. xif.
    { (* L w = L v *)
      xclose~ g. xrets~. splits~.
      intro Hpath. forwards~: prove_path_reverse Hpath. forwards~: Hres.
      applys~ reachable_same_level. }
    { (* L w <> L v *)
      xclose~ g. xrets~. splits~.
      { intros. applys~ exploit_reachable_incoming_src_marked. }
      { left. splits~. intros; unpack. forwards~: reachable_same_level. } } }
Qed.

Hint Extern 1 (RegisterSpec backward_traversal) => Provide backward_traversal_spec.

Definition nodes_below G L (l: int): set node :=
  \set{ x \in nodes G | L x < l }.

Lemma finite_nodes_below : forall G L l, finite (nodes_below G L l).
Proof.
  eauto using finite_incl, comprehension_incl, finite_graph.
Qed.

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
  ~ mem x nodes \/ L x >= new_level ->
  updateL nodes new_level L x = L x.
Proof.
  intros. rewrite updateL_eq; case_if~; unpack.
  branches. false. math.
Qed.

Lemma updateL_upd : forall nodes new_level L x,
  mem x nodes ->
  L x <= new_level ->
  updateL nodes new_level L x = new_level.
Proof.
  intros. rewrite updateL_eq; case_if~. rew_logic in *.
  branches. false. math.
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
  intros. rewrite updateL_last_eq. case_if~.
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
  intros. rewrite updateStack_last_eq. case_if~.
Qed.

Lemma updateStack_last_upd : forall nodes new_level L stack x,
  L x < new_level ->
  updateStack (nodes & x) new_level L stack = x :: updateStack nodes new_level L stack.
Proof.
  intros. rewrite updateStack_last_eq. case_if~.
Qed.

Lemma updateStack_mem : forall nodes new_level L stack x,
  mem x (updateStack nodes new_level L stack) <->
  (mem x nodes /\ L x < new_level) \/ mem x stack.
Proof.
  intros. unfold updateStack. rew_listx~. tauto.
Qed.

Lemma updateStack_noduplicates : forall nodes new_level L stack,
  noduplicates nodes ->
  noduplicates stack ->
  Forall (fun x => L x = new_level) stack ->
  noduplicates (updateStack nodes new_level L stack).
Proof.
  intros. unfold updateStack.
  applys~ noduplicates_app.
  { rewrite noduplicates_rev. applys~ noduplicates_filter. }
  { intro. rew_listx. intros; unpack.
    forwards~: Forall_mem_inv. math. }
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
  ~ mem y nodes \/ L y > new_level ->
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

Lemma updateI_upd_samelevel : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  L y = new_level ->
  updateI nodes new_level L x I y = I y \u \{x}.
Proof.
  intros. rewrite~ updateI_eq. case_if~.
Qed.

Lemma updateI_upd_lowerlevel : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  L y < new_level ->
  updateI nodes new_level L x I y = \{x}.
Proof.
  intros. rewrite~ updateI_eq. case_if~. math. case_if~.
Qed.

Lemma updateI_upd_noupd : forall nodes new_level L x y I,
  noduplicates nodes ->
  mem y nodes ->
  L y > new_level ->
  updateI nodes new_level L x I y = I y.
Proof.
  intros. rewrite~ updateI_eq. case_if~. math. case_if~.
Qed.

Lemma nodes_below_fupdate : forall G L x l,
  L x < l ->
  nodes_below G (fupdate L x l) l = nodes_below G L l \- \{x}.
Proof.
  intros. unfold nodes_below. rew_set. intro z.
  splits; intro; rew_set in *; unpack.
  - rewrite fupdate_eq in *. case_if~. false. math.
  - fupdate_case.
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

Lemma has_edge_of_mem : forall G ys x y,
  to_set ys = out_edges G x -> mem y ys -> has_edge G x y.
Proof.
  introv H ?. rewrite <-out_edges_has_edge. rewrite~ <-H.
Qed.

Hint Resolve has_edge_of_mem.

Lemma mem_of_has_edge : forall G ys x y,
  to_set ys = out_edges G x -> has_edge G x y -> mem y ys.
Proof.
  introv H ?. rewrite <-out_edges_has_edge in *. rewrites~ <-H in *.
Qed.

Hint Resolve mem_of_has_edge.

Lemma termination_lemma : forall G L new_level stack y ys,
  noduplicates ys ->
  Forall (fun y => y \in nodes G) ys ->
  ~ mem y ys ->
  y \in nodes G ->
  L y < new_level ->
  card (nodes_below G (fupdate (updateL ys new_level L) y new_level) new_level) +
   (1 + length (updateStack ys new_level L stack)) <=
  card (nodes_below G L new_level) + length stack.
 Proof.
  intros.
  rewrite nodes_below_fupdate by rewrites~ updateL_same.
  rewrite nodes_below_updateL.
  rewrite card_diff_single'; cycle 1.
  { now auto using finite_remove, finite_nodes_below. }
  { rew_set. rew_logic'. unfold nodes_below. rew_set. splits~. }
  ring_simplify. rewrite card_diff_incl'; cycle 1.
  { now auto using finite_nodes_below. }
  { applys finite_of_list_covers ys. intros ?. rew_set. tauto. }
  { rew_set. intros x'. rew_set. unfold nodes_below. rew_set.
    intros; unpack. splits~. forwards~: Forall_mem_inv. }
  unfold updateStack. rew_list.
  enough (length (filter (fun x => L x < new_level) ys)
          <= card \set{x | mem x ys /\ L x < new_level})
    by math.
  erewrite list_repr_inv_card. unfold length. reflexivity.
  split. now apply~ noduplicates_filter.
  introx x'. rew_listx. rew_set. tauto.
Qed.

Definition L_loop_inv G L stack :=
  forall x y,
    has_edge G x y ->
    ~ mem x stack ->
    L x <= L y.

Definition I_loop_inv G level L I stack :=
  forall x y,
    has_edge G x y ->
    If L x = level /\ L y < level then
      mem x stack
    else If L x = level /\ L y = level then
      (x \in I y <-> ~ mem x stack)
    else If L x <> level \/ L y > level then
      (x \in I y <-> L x = L y)
    else
      False.

Lemma L_loop_inv_nil : forall G L,
  L_loop_inv G L nil ->
  levels_pseudotopo G L.
Proof.
  intros. unfolds L_loop_inv.
  introx ? ?. applys~ H. rew_listx~.
Qed.

Lemma I_loop_inv_nil : forall G level L I,
  (forall x, forall_ y \in I x, has_edge G y x) ->
  I_loop_inv G level L I nil ->
  I = incoming_level G L.
Proof.
  introv ? HInv. unfolds I_loop_inv. extens. intros x y. iff HI.
  - splits~. change (I x y) with (y \in I x) in HI.
    specializes HInv y x __. rew_listx in HInv.
    repeat case_if~. tauto.
  - destruct HI. specializes HInv y x __. rew_listx in HInv.
    repeat case_if~; tauto.
Qed.

Lemma L_loop_inv_step : forall G level L x ys stack,
  L x = level ->
  to_set ys = out_edges G x ->
  L_loop_inv G L (x :: stack) ->
  L_loop_inv G (updateL ys level L) (updateStack ys level L stack).
Proof.
  introv ? ? HL. unfold L_loop_inv in *.
  intros x' y' ? Hstack'. specializes HL x' y' __.
  rew_listx in HL. rew_logic in HL.
  rewrite updateStack_mem in Hstack'. rew_logic in Hstack'. destruct Hstack' as [? ?].
  rewrites~ (>> updateL_same x').
  tests: (x' = x).
  { rewrite updateL_eq. case_if~. rew_logic in C. branches; [now false~ | math]. }
  specializes~ HL __. rewrite updateL_eq. case_if~.
Qed.

Lemma I_loop_inv_step : forall G level L I x ys stack,
  noduplicates ys ->
  noduplicates stack ->
  L x = level ->
  ~ mem x stack ->
  to_set ys = out_edges G x ->
  L_loop_inv G L (x :: stack) ->
  I_loop_inv G level L I (x :: stack) ->
  I_loop_inv G level
    (updateL ys level L)
    (updateI ys level L x I)
    (updateStack ys level L stack).
Proof.
  introv ? ? ? ? ? HL HI. introx x' y'.
  eapply L_loop_inv_step in HL; eauto. specializes HI x' y' __.
  rew_listx in HI.

  case_if; unpack.
  { (* L' x' = new_level /\ L' y' < new_level -> mem x' stack'' *)
    absurds. intro. forwards~: HL. math. }

  rew_logic in C. case_if; unpack.
  { (* L' x' = new_level /\ L' y' = new_level *)
    clear C.
    repeat case_if in HI; unpack.
    { (* L x' = new_level /\ L y' < new_level *)
      on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite~ updateL_eq in H).
      case_if~; [| false; math]; unpack.
      rewrite~ updateI_upd_lowerlevel. rew_set.

      rewrite updateStack_mem. split; [| tauto]. intros ->. rew_logic.
      splits~. now intuition math. }

    { (* L x' = new_level /\ L y' = new_level *)
      clear C. rew_logic in HI.
      tests: (mem y' ys).
      { rewrite~ updateI_upd_samelevel. rew_set. rewrite updateStack_mem.
        rew_logic'. split.
        { intros [|]. split; [intuition math | tauto].
          split; [intuition math | substs~]. }
        { intros; unpack. rewrite HI. tests~: (x' = x). } }

      { rewrite~ updateI_same. rewrite HI, updateStack_mem. rew_logic.
        splits; intros; unpack; [ intuition math |]. splits~. intros ->.
        asserts~: (mem y' ys). false. }
    }

    { (* L x' <> new_level \/ L y' > new_level *)
      clears C C0.
      branches; swap 1 2.
      { false. on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite~ updateL_same in H). math. }
      assert (L x' < level).
      { on (\< updateL _ _ _ x' = _ \>) (fun H => rewrite updateL_eq in H).
        case_if~. }
      assert (mem x' ys).
      { on (\< updateL _ _ _ x' = _ \>) (fun H => rewrite updateL_eq in H).
        case_if~; unpack; auto. }
      rewrite updateStack_mem. rew_logic'.
      tests: (mem y' ys).
      { rewrite~ updateI_eq. case_if.
        { rew_set. rew_logic. rewrite HI. splits~. tests~: (x' = x). }
        { case_if. { rew_set. tests~: (x' = x). } { rewrite~ HI. } } }
      { rewrite~ updateI_same. rewrite HI.
        on (\< updateL _ _ _ y' = _ \>) (fun H => rewrite~ updateL_same in H). } } }

  rew_logic in C0. case_if.
  { (* L' x' <> new_level \/ L' y' > new_level *)
    clears C C0.
    repeat case_if in HI; unpack.
    { (* L x' = new_level /\ L y' < new_level *)
      rewrite !updateL_eq in *.
      repeat (case_if || branches); unpack; first [ now auto | math ]. }

    { (* L x' = new_level /\ L y' = new_level *)
      rewrite !updateL_eq in *.
      repeat (case_if || branches); unpack; first [ now auto | math ]. }

    { (* L x' <> new_level \/ L y' > new_level *)
      clears C C0.

      tests: (mem y' ys).
      { rewrite~ updateI_eq.
        case_if; rew_set;
        try case_if; rewrite ?HI, !updateL_eq in *;
        split; intros; repeat (case_if || branches); unpack;
          try first [ now auto | false~ | math ].
      }
      { rewrite~ updateI_same. rewrite HI.
        rewrite updateL_same with (x := y'); auto.
        rewrite !updateL_eq in *.
        branches; branches; split; intros; repeat case_if~; case_if~. } } }

    { rew_logic in C1. (* ?? *) unpack.
      repeat ((branches; try now false); []). math. }
Qed.

Hint Resolve noduplicates_cons_tail noduplicates_cons_nomem.

Definition visit_forward_spec :
  forall g G L M I E,
  forall (new_level: int) (visited_backward: mark) (stack: list node),
  acyclic G ->
  noduplicates stack ->
  Forall (fun x => x \in nodes G) stack ->
  Forall (fun x => L x = new_level) stack ->
  (forall x y, y \in I x -> has_edge G y x) ->
  L_loop_inv G L stack ->
  I_loop_inv G new_level L I stack ->

  app visit_forward [g new_level visited_backward stack]
    PRE (g ~> GraphImpl G L M I E)
    POST (fun (res: forward_traversal_result_) =>
      Hexists L' I', g ~> GraphImpl G L' M I' E \*
      \[
        (forall x, L x <= L' x) /\
        match res with
         | F_FoundPath => True
         | F_Done =>
           levels_pseudotopo G L' /\
           I' = incoming_level G L'
         end ]).
Proof.
  introv. sets_eq measure: (card (nodes_below G L new_level) + length stack).
  gen L M I stack. induction_wf IH: (downto 0) measure; hide IH.
  introv ?. subst measure. xcf.
  xmatch_no_intros.
  { (* the stack is empty, we are done. *)
    intros ->. xrets~.
    eauto using I_loop_inv_nil, L_loop_inv_nil with maths. }

  Transparent node. fold node in *. (* ?? *) Global Opaque node.
  xcleanpat. intros x stack' ->.
  rewrite Forall_cons_eq in *. unpack.
  xapps~. xapps~. xif as Is_marked.
  { (* we found a path to a marked node, we are done *)
    xret~. }
  xapp~ as ys. intros [ys_nodup Hys].

  xfun as foldf. hide Sfoldf. xlet as stack''.

  (* Loop invariant for fold *)
  xapp ys (fun (visited: list node) (acc: list node) =>
    let L' := updateL visited new_level L in
    let I' := updateI visited new_level L x I in
    g ~> GraphImpl G L' M I' E \*
    \[ acc = updateStack visited new_level L stack' /\
       Forall (fun x => x \in nodes G) acc /\
       Forall (fun x => L' x = new_level) acc /\
       (forall x' y', y' \in I' x' -> has_edge G y' x') /\
       (card (nodes_below G L' new_level) + length acc <=
        card (nodes_below G L new_level) + length stack')
    ]
  ). exact nil.

  (* body of the loop *)
  { unfold cca_normal.
    intros y ys' acc ?. xpull; introx I'; unpack.

    (* TODO: move into separate lemmas? *)
    assert (has_edge G x y).
    { (* TODO: fix asserts~ ? *)
      assert (mem y ys).
      { destruct (\< prefix _ ys \>). subst ys. rew_listx~. }
      auto_tilde. }

    assert (~ mem y ys').
    { forwards~: noduplicates_prefix. forwards~ [? ?]: noduplicates_last_inv. }

    xapp. xapps~. xrets.
    rewrite~ updateL_same. xif.
    { rewrite~ updateL_last_same.
      rewrite~ updateStack_last_same.
      rewrite~ updateI_last_upd_samelevel.
       xapps~. xrets. splits~.
       intros x' y'. unfold fupdate_add. fupdate_case. subst x'.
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
    - substs~.
    - rew_listx~.
    - rew_listx. fupdate_case. splits~.
      applys~ Forall_pred_incl. intros ? ?. fupdate_case.
    - intros x' y'. fupdate_case. subst x'. rew_set. intros ->. auto.
    - rew_listx. subst acc. applys~ termination_lemma.
      { forwards~: noduplicates_prefix. forwards~[? ?]: noduplicates_last_inv. }
      { rewrite Forall_eq_forall_mem. introx z.
        asserts~: (has_edge G x z).
        { rewrite <-out_edges_has_edge, <-Hys. rewrite <-mem_to_set.
          destruct (\< prefix _ _ \>). subst ys. rew_listx~. }
        auto_tilde. }
  }

  (* Loop precondition *)
  { rewrite~ updateL_nil. }

  (* The end of the program *)
  xpull. intros res I' ->; unpack.

  (* Terminal recursive call: prove the recursive invariants *)
  subst stack''. xapp~.
  { rew_list~. }
  { applys~ updateStack_noduplicates. }
  { applys~ L_loop_inv_step. }
  { applys~ I_loop_inv_step. }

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
  { intros x y. fupdate_case.
    - rew_set; tauto.
    - rewrites~ (>>Inv_incoming).
      change (y \in incoming_level G L x) with (incoming_level G L x y). autos~.
      (* sketchy *) }
  { introx x y.
    on (\< ~ mem _ _ \>) (fun H => rew_listx in H; rew_logic in H).
    fupdate_case. forwards~: Inv_pseudotopo x y. fupdate_case. subst~. }
  { introx x y. rew_listx. rew_logic. rewrite !fupdate_eq.
    forwards~: Inv_pseudotopo x y.
    asserts HI: (x \in I y <-> L x = L y).
    { rewrites~ (>>Inv_incoming).
      change (x \in incoming_level G L y) with (incoming_level G L y x). (* sketchy *)
      unfold incoming_level. tauto. }
    repeat case_if; rewrite ?HI in *; rew_logic in *; unpack; repeat branches;
      subst; try (split; intro); try first [ now auto | math ].
  }

  intros res. hpull as L' I'. intros. destruct res; unpack.
  { hsimpl. }
  { xclose~ g.
    (* Prove [Inv] on the updated graph. *)
    constructors.
    { applys~ Inv_acyclic. }
    { (* the pseudotopological ordering has been restored *)
      auto. }
    { (* levels can only increase so they are still bigger than 1 *)
      intro x. rewrite <-(\<< fupdate _ _ _ _ <= L' _ \>>).
      fupdate_case. rewrites~ (>> Inv_levels w). applys~ Inv_levels. }
    { (* incoming edges are valid *)
      auto. }
    { applys~ Inv_entries_domain. }
    { applys~ Inv_entries_inj. } }
Qed.

Hint Extern 1 (RegisterSpec forward_traversal) =>
  Provide forward_traversal_spec.

Lemma exists_path_spec : forall g G L M E x y,
  x \in nodes G ->
  y \in nodes G ->
  app exists_path [g x y]
    PRE (g ~> Graph G L M E)
    POST (fun (b:bool) =>
      if b then
        Hexists M' I' L', g ~> GraphImpl G L' M' I' E \*
        \[ reachable (has_edge G) x y ]
      else
        Hexists M' L', g ~> Graph G L' M' E \*
        \[ ~ reachable (has_edge G) x y ]).
Proof.
  intros. xcf. xopen g. xpull; intros I ?.
  xapps~. xif.
  { (* x = y *)
    subst y. xrets. apply rtclosure_refl. }
  xapps~. xapps~. xif as CC.
  { (* L x > L y *)
    xclose~ g. xrets. intro.
    forwards~: Inv_pseudotopo_reachable x y. math. }

  asserts~: (L x <= L y). clear CC.
  xclose~ g. xapp~ L as bres. intros M' Hres. xmatch.
  { (* B_Found *)
    xret. xopen g. hsimpl~. }
  { (* B_Done *)
    xrets. unpack. assumption. }
  { (* B_Continue *)
    destruct Hres as [Hres1 Hres2].
    xapp~ as fres. { branches; math. }
    xmatch.
    { (* F_FoundPath *)
      xpull; intros L' I'. xrets.
      admit. (* TODO *) }
    { (* F_Done *)
      xpull; intros L'. xrets.
      admit. (* TODO *) } }
Qed.

Hint Extern 1 (RegisterSpec exists_path) =>
  Provide exists_path_spec.
