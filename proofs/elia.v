Require Import ZArith.
Open Scope Z_scope.
Require Import List.
Require Import Template.All.
Import ListNotations MonadNotation.

Inductive expr :=
| EVar : nat -> bool -> expr
| EAdd : expr -> expr -> expr
| EAbstr : nat -> bool -> expr.

Ltac find_in t l nl kfound knotfound :=
  lazymatch l with
  | [] => knotfound tt
  | ?t' :: ?l' =>
    match nl with S ?nl' =>
    lazymatch t with
    | t' => kfound nl'
    | _ => find_in t l' nl' kfound knotfound
    end end
  end.

Ltac reflect_expr' term sign abstr nabstr cont :=
  lazymatch term with
  | tApp (tConst "Coq.ZArith.BinIntDef.Z.add" []) [?x; ?y] =>
    reflect_expr' x sign abstr nabstr ltac:(fun e1 abstr1 nabstr1 =>
    reflect_expr' y sign abstr1 nabstr1 ltac:(fun e2 abstr2 nabstr2 =>
    cont (EAdd e1 e2) abstr2 nabstr2))
  | tApp (tConst "Coq.ZArith.BinIntDef.Z.sub" []) [?x; ?y] =>
    let sign_op := eval cbv in (negb sign) in
    reflect_expr' x sign abstr nabstr ltac:(fun e1 abstr1 nabstr1 =>
    reflect_expr' y sign_op abstr1 nabstr1 ltac:(fun e2 abstr2 nabstr2 =>
    cont (EAdd e1 e2) abstr2 nabstr2))
  | tRel ?n =>
    cont (EVar n sign) abstr nabstr
  | ?x =>
    denote_term x ltac:(fun dx =>
    find_in dx abstr nabstr
      ltac:(fun id => cont (EAbstr id sign) abstr nabstr)
      ltac:(fun tt => cont (EAbstr nabstr sign) (dx :: abstr) (S nabstr)))
  end.

Ltac list_rev_aux l acc :=
  lazymatch l with
  | [] => constr:(acc)
  | ?x :: ?xs => list_rev_aux xs constr:(x :: acc)
  end.

Ltac reflect_expr term cont :=
  reflect_expr' term true (@nil Z) O
    ltac:(fun e abstr nabstr => cont e ltac:(list_rev_aux abstr (@nil Z))).

Goal 5 + 3 + 5 - 2 + 5 = 0.
  match goal with |- ?X = _ =>
    quote_term X ltac:(fun t =>
    reflect_expr t ltac:(fun e abstr => idtac e abstr))
  end.
Abort.

Ltac skip_ex t cont :=
  lazymatch t with
  | tApp
      (tInd {| inductive_mind := "Coq.Init.Logic.ex"; inductive_ind := 0 |} [])
      [tInd {| inductive_mind := "Coq.Numbers.BinNums.Z"; inductive_ind := 0 |} [];
       tLambda (nNamed _) _ ?body]
    =>
    skip_ex body cont
  | tApp
      (tInd {| inductive_mind := "Coq.Init.Specif.sigT"; inductive_ind := 0 |} [])
      [tInd {| inductive_mind := "Coq.Numbers.BinNums.Z"; inductive_ind := 0 |} [];
       tLambda (nNamed _) _ ?body]
    =>
    skip_ex body cont
  | tApp
      (tInd {| inductive_mind := "Coq.Init.Specif.sig"; inductive_ind := 0 |} [])
      [tInd {| inductive_mind := "Coq.Numbers.BinNums.Z"; inductive_ind := 0 |} [];
       tLambda (nNamed _) _ ?body]
    =>
    skip_ex body cont
  | _ =>
    cont t
  end.

Ltac quote_under_ex term cont :=
  quote_term term ltac:(fun t => skip_ex t cont).

Ltac reflect_ineqs' term abstr nabstr cont :=
  lazymatch term with
  | tApp (tInd {| inductive_mind := "Coq.Init.Logic.and"; inductive_ind := 0 |} [])
      [?x; ?y] =>
    reflect_ineqs' x abstr nabstr ltac:(fun rx abstr1 nabstr1 =>
    reflect_ineqs' y abstr1 nabstr1 ltac:(fun ry abstr2 nabstr2 =>
    cont constr:(rx ++ ry) abstr2 nabstr2))
  | tApp (tConst "Coq.ZArith.BinInt.Z.le" []) [?x; ?y] =>
    reflect_expr' x true abstr nabstr ltac:(fun e1 abstr1 nabstr1 =>
    reflect_expr' y true abstr1 nabstr1 ltac:(fun e2 abstr2 nabstr2 =>
    cont constr:([(e1, e2)]) abstr2 nabstr2))
  | tApp (tConst "Coq.ZArith.BinInt.Z.ge" []) [?x; ?y] =>
    reflect_expr' x true abstr nabstr ltac:(fun e1 abstr1 nabstr1 =>
    reflect_expr' y true abstr1 nabstr1 ltac:(fun e2 abstr2 nabstr2 =>
    cont constr:([(e2, e1)]) abstr2 nabstr2))
  end.

Ltac reflect_ineqs term cont :=
  reflect_ineqs' term (@nil Z) O
    ltac:(fun e abstr nabstr => cont e ltac:(list_rev_aux abstr (@nil Z))).

Goal 3 + 5 - 2 <= 0.
  match goal with |- ?X =>
    quote_term X ltac:(fun t =>
    reflect_ineqs t ltac:(fun e abstr => idtac e abstr))
  end.
Abort.

Fixpoint add_var (l: list (nat * bool)) (n: nat) (b: bool): option (list (nat * bool)) :=
  match l with
  | [] => ret [(n, b)]
  | (n', b') :: l' =>
    if Nat.eq_dec n n' then (
      if bool_eq b b' then None
      else ret l'
    ) else
      l'' <- add_var l' n b ;;
      ret ((n', b') :: l'')
  end.

Fixpoint merge_vars (l1 l2: list (nat * bool)): option (list (nat * bool)) :=
  match l1 with
  | [] => ret l2
  | (n, b) :: l1' =>
    l2' <- add_var l2 n b ;;
    merge_vars l1' l2'
  end.

Notation "'do' ( x , y ) <- c1 ;; c2" := (@bind _ _ _ _ c1 (fun '(x,y) => c2))
    (at level 100, c1 at next level, right associativity) : monad_scope.

Notation exprnf := (list (nat * bool) * list (nat * bool))%type.

Definition add_nf (e1 e2: exprnf): option exprnf :=
  let '(vars1, cst1) := e1 in
  let '(vars2, cst2) := e2 in
  vars <- merge_vars vars1 vars2 ;;
  ret (vars, cst1 ++ cst2).

Definition neg_nf (e: exprnf): exprnf :=
  let '(vars, cst) := e in
  let vars' := List.map (fun '(n, b) => (n, negb b)) vars in
  let cst' := List.map (fun '(x,b) => (x, negb b)) cst in
  (vars', cst').

Fixpoint nf (e: expr): option exprnf :=
  match e with
  | EAdd e1 e2 =>
    e1nf <- nf e1 ;;
    e2nf <- nf e2 ;;
    add_nf e1nf e2nf
  | EVar n b =>
    ret ([(n, b)], [])
  | EAbstr x b =>
    ret ([], [(x, b)])
  end.

Fixpoint maxvar (e: expr): option nat :=
  match e with
  | EAdd e1 e2 =>
    match maxvar e1 with
    | None => maxvar e2
    | Some n1 =>
      match maxvar e2 with
      | None => ret n1
      | Some n2 => ret (Nat.max n1 n2)
      end
    end
  | EVar n _ => ret n
  | EAbstr _ _ => None
  end.

(* HACK *)
Definition maxvar2 '((e1, e2): expr * expr): option nat :=
  maxvar (EAdd e1 e2).

Fixpoint split_var (var: nat) (l: list (nat * bool)): option (bool * list (nat * bool)) :=
  match l with
  | [] => None
  | (n, b) :: l' =>
    if Nat.eq_dec var n then
      ret (b, l')
    else
      do (b', l'') <- split_var var l' ;;
      ret (b', (n, b) :: l'')
  end.

Definition classify_ineqs (var: nat) (ineqs: list exprnf):
  list exprnf * list exprnf * list exprnf
:=
  fold_left (fun '(aj, bj, phi) '(vars, cst) =>
    match split_var var vars with
    | Some (true, vars') =>
      (aj, neg_nf (vars', cst) :: bj, phi)
    | Some (false, vars') =>
      ((vars', cst) :: aj, bj, phi)
    | None =>
      (aj, bj, (vars, cst) :: phi)
    end) ineqs ([], [], []).

Inductive var_assign :=
  | maxof : list exprnf -> var_assign
  | minof : list exprnf -> var_assign
  | whatever : var_assign.

Definition step (var: nat) (ineqs: list exprnf): option (var_assign * list exprnf) :=
  let '(aj, bj, phi) := classify_ineqs var ineqs in
  match (aj, bj) with
  | ([], []) => ret (whatever, phi)
  | ([], _) => ret (minof bj, phi)
  | (_, []) => ret (maxof aj, phi)
  | (_, _) =>
    let assign := maxof aj in (* could also be [minof bj] *)
    ineqs' <-
      monad_fold_left (fun ineqs' a =>
        monad_fold_left (fun ineqs' b =>
          ab <- add_nf a (neg_nf b) ;;
          ret (ab :: ineqs')
        ) bj ineqs'
      ) aj phi ;;
    ret (assign, ineqs')
  end.

Fixpoint loop (fuel: nat)
  (var maxvar: nat) (assign: list var_assign) (ineqs: list exprnf) :
  option (list var_assign * list exprnf)
:=
  if Nat.ltb maxvar var then ret (assign, ineqs)
  else (
    do (var_asgn, ineqs') <- step var ineqs ;;
    match fuel with
    | O => None
    | S fuel' => loop fuel' (S var) maxvar (var_asgn :: assign) ineqs'
    end
  ).

Definition reduce_error {A} (f: A -> A -> A) (l : list A) : option A
  := match l with
     | [] => None
     | x :: xs => Some (fold_left f xs x)
     end.

Definition reduce {A} (f: A -> A -> A) (l : list A) (a: A) : A
  := match l with
     | [] => a
     | x :: xs => fold_left f xs x
     end.

Inductive constant :=
  | CAbstr : nat -> constant
  | COpp : constant -> constant
  | CAdd : constant -> constant -> constant
  | CSub : constant -> constant -> constant
  | CMax : constant -> constant -> constant
  | CMin : constant -> constant -> constant
  | C0 : constant.

Definition compute_exprnf_cst (cst: list (nat * bool)): constant :=
  match cst with
  | [] => C0
  | (e, b) :: cst' =>
    fold_left (fun acc '(e, b) =>
      if (b:bool) then CAdd acc (CAbstr e) else CSub acc (CAbstr e)
    ) cst' (if (b:bool) then CAbstr e else COpp (CAbstr e))
  end.

Fixpoint compute_assign
  (maxvar assignClen: nat) (assign: list var_assign) (assignC: list constant) :
  option (list constant)
:=
  match assign with
  | [] => ret assignC
  | a :: assign' =>
    let get_value := (fun var =>
      let revidx := (maxvar - var)%nat in
      let idx := (assignClen - 1 - revidx)%nat in
      nth_error assignC idx
    ) in
    let compute_exprnf := (fun '(vars, cst) =>
      monad_fold_left (fun acc '(var, b) =>
        var_value <- get_value var ;;
        ret (if (b:bool) then CAdd acc var_value else CSub acc var_value)
      ) vars (compute_exprnf_cst cst)
    ) in
    match a with
    | whatever => compute_assign maxvar (S assignClen) assign' (C0 :: assignC)
    | maxof l =>
      lc <- monad_map compute_exprnf l ;;
      a_assign <- reduce_error CMax lc ;;
      compute_assign maxvar (S assignClen) assign' (a_assign :: assignC)
    | minof l =>
      lc <- monad_map compute_exprnf l ;;
      a_assign <- reduce_error CMin lc ;;
      compute_assign maxvar (S assignClen) assign' (a_assign :: assignC)
    end
  end.

(* Fixpoint expr_abstract_terms (e: expr): list Z := *)
(*   match e with *)
(*   | EAdd e1 e2 => expr_abstract_terms e1 ++ expr_abstract_terms e2 *)
(*   | EVar _ _ => [] *)
(*   | EAbstr x _ => [x] *)
(*   end. *)

(* Definition ineqs_abstract_terms (ineqs: list (expr * expr)): list Z := *)
(*   fold_left (fun acc '(e1, e2) => *)
(*     acc ++ expr_abstract_terms e1 ++ expr_abstract_terms e2 *)
(*   ) ineqs []. *)

Definition main_pre (ineqs: list (expr * expr)): option (nat * list exprnf) :=
  maxvar <- fold_left (fun acc ee =>
    match (maxvar2 ee, acc) with
    | (None, _) => acc
    | (Some m, None) => Some m
    | (Some m, Some m') => Some (Nat.max m m')
    end
  ) ineqs None ;;
  ineqs_nf <- monad_map (fun '(e1, e2) =>
    e1nf <- nf e1 ;;
    e2nf <- nf e2 ;;
    add_nf e1nf (neg_nf e2nf)
  ) ineqs ;;
  ret (maxvar, ineqs_nf).

Definition main (ineqs: list (expr * expr)): option (list constant * list constant) :=
  do (maxvar, ineqs_nf) <- main_pre ineqs ;;
  do (assign, final_ineqs) <- loop 5000 0 maxvar [] ineqs_nf ;;
  assignC <- compute_assign maxvar O assign [] ;;
  final_ineqs <- monad_map (fun (e: exprnf) =>
    match e with
    | ([], cst) => Some (compute_exprnf_cst cst)
    | _ => None
    end
  ) final_ineqs ;;
  ret (assignC, final_ineqs).

Fixpoint denote_constant (abstr: list Z) (c: constant) : option Z :=
  match c with
  | CAbstr n => nth_error abstr n
  | COpp c =>
    z <- denote_constant abstr c ;;
    ret (- z)
  | CAdd c1 c2 =>
    z1 <- denote_constant abstr c1 ;;
    z2 <- denote_constant abstr c2 ;;
    ret (z1 + z2)
  | CSub c1 c2 =>
    z1 <- denote_constant abstr c1 ;;
    z2 <- denote_constant abstr c2 ;;
    ret (z1 - z2)
  | CMax c1 c2 =>
    z1 <- denote_constant abstr c1 ;;
    z2 <- denote_constant abstr c2 ;;
    ret (Z.max z1 z2)
  | CMin c1 c2 =>
    z1 <- denote_constant abstr c1 ;;
    z2 <- denote_constant abstr c2 ;;
    ret (Z.min z1 z2)
  | C0 => Some 0
  end.

Definition denote_assign (abstr: list Z) (assign: list constant): option (list Z)
:=
  monad_map (denote_constant abstr) assign.

Definition denote_final_ineqs
  (abstr: list Z) (final_ineqs: list constant) : option Prop
:=
  ineqs <-
    monad_map (fun c =>
      z <- denote_constant abstr c ;;
      ret (z <= 0)
    ) final_ineqs ;;
  ret (reduce and ineqs True).

Ltac do_ex l :=
  lazymatch l with
  | nil => idtac
  | ?x :: ?xs =>
    do_ex xs;
    exists x
  end.

Require Import Psatz.
Require Import ssreflect.

(* Ltac abstract_over tms cont := *)
(*   lazymatch tms with *)
(*   | [] => cont ltac:(fun tt => idtac) ltac:(fun tt => idtac) *)
(*   | ?tm :: ?tms' => *)
(*     let X := fresh "x" in *)
(*     let XH := fresh in *)
(*     let z := fresh "z" in *)
(*     set X := tm; assert (X = tm) as XH by reflexivity; *)
(*     revert XH; generalize X; clear X; intros; *)
(*     abstract_over tms' ltac:(fun concretize cleanup => *)
(*       cont ltac:(fun tt => subst X; concretize tt) *)
(*            ltac:(fun tt => clear XH; cleanup tt) *)
(*     ) *)
(*   end. *)

Ltac abstract_over tms cont :=
  lazymatch tms with
  | [] => cont constr:(@nil Z)
  | ?tm :: ?tms' =>
    let X := fresh "x" in
    set X := tm;
    abstract_over tms' ltac:(fun XS => cont constr:(X :: XS))
  end.

Goal 0 <= 1.
  let tms := constr:([0;1]) in
  abstract_over tms ltac:(fun XS => idtac XS).
Abort.

Ltac abstract_quote cont :=
  match goal with |- ?X =>
    quote_under_ex X ltac:(fun t =>
      reflect_ineqs t ltac:(fun rt abstr =>
        abstract_over abstr ltac:(fun abstr' =>
        cont rt abstr'
      )))
  end.

Ltac subst_all l :=
  lazymatch l with
  | [] => idtac
  | ?X :: ?XS => subst X; subst_all XS
  end.

Ltac elia_core :=
  abstract_quote ltac:(fun rt abstr =>
    let main_ret := eval cbn in (main rt) in
    match main_ret with
    | Some (?l, ?final) =>
      let final :=
          eval cbn [denote_final_ineqs denote_constant
                    monad_map reduce fold_left nth_error
                    ret bind option_monad]
      in (denote_final_ineqs abstr final) in
      let l :=
          eval cbn [denote_assign denote_constant
                    nth_error monad_map ret bind option_monad]
      in (denote_assign abstr l) in
      match final with Some ?finalP =>
      match l with Some ?l =>
        cut finalP; cycle 1;
        [ subst_all abstr | intro; do_ex l ]
      end end
    end
    ).

Ltac elia :=
  elia_core;
  [ first [ lia
          | match goal with |- ?X =>
              fail 100 "Unable to prove reduced system: " X
            end]
  | lia ].

Goal exists a b, 0 <= a /\ a <= 5 /\ b >= 3.
  elia_core. lia. lia.
Qed.

Goal exists a b, 0 <= a /\ a <= b /\ b <= -3.
  elia_core. Fail lia.
Abort.

Arguments Z.add : simpl nomatch.
Arguments Z.sub : simpl nomatch.

Goal
  forall incoming_cost stop_cost ifold_remaining_cost step_cost,
  exists a b c,
  0 <= a /\
  0 <= b /\
  0 <= (a - step_cost) /\
  1 <= c /\
  (1 + (incoming_cost tt + (stop_cost + ifold_remaining_cost tt))) <= c /\
  step_cost <= a /\ (1 + (incoming_cost tt + ifold_remaining_cost tt)) <= b.
Proof.
  intros. elia_core. lia. lia.
Qed.
