(* This implements the algorithm of incremental cycle detection described in
   Section 2 of the following paper:

   A New Approach to Incremental Cycle Detection and Related Problems

   Bender, M. A., Fineman, J. T., Gilbert, S., & Tarjan, R. E. (2015).

   https://dl.acm.org/citation.cfm?id=2756553
*)

(* TODO
   - Generalize the structure for the accumulator of nodes to explore, for graph
   traversal functions. Currently this is a list (used as a stack), which makes
   the traversal a DFS, but it could be any bag-like structure (e.g. a Queue for
   a BFS). Being able to try different bag-like structures will be useful to
   make experiments. In particular JHJ wonders if using a Queue would be a good
   idea as graphs are likely to contain "hubs" (nodes with a lot of successors).
*)

(******************************************************************************)

(* Interruptible fold_left *)
let rec ifold f l acc =
  match l with
  | [] -> (acc, true)
  | x :: xs ->
    let ret = f x acc in
    if snd ret then ifold f xs (fst ret)
    else ret

let continue_with (x: 'a): 'a * bool =
  (x, true)

let break_with (x: 'a): 'a * bool =
  (x, false)

(******************************************************************************)
(* The implementation of the algorithm only depends on an abstract graph
   structure, assuming it provides the following types and functions.

   For the time being, we avoid using functors and provide dummy implementations
   for what will be functor arguments. *)

type graph
type node
type mark

let get_fresh_mark (g: graph): mark =
  assert false
let mark_eq (m1: mark) (m2: mark): bool =
  assert false

let node_eq (n1: node) (n2: node): bool =
  assert false
let get_mark (g: graph) (n: node): mark =
  assert false
let set_mark (g: graph) (n: node) (m: mark): unit =
  assert false
let get_level (g: graph) (n: node): int =
  assert false
let set_level (g: graph) (n: node) (l: int): unit =
   assert false

let incoming (g: graph) (n: node): node list =
  assert false
let clear_incoming (g: graph) (n: node): unit =
  assert false

let add_incoming (g: graph) (n1: node) (n2: node): unit =
  assert false
let set_incoming_singleton (g: graph) (n1: node) (n2: node): unit =
  assert false

let outgoing (g: graph) (n: node): node list =
  assert false

let raw_add_edge (g: graph) (n1: node) (n2: node): unit =
  assert false
let check_edge (g: graph) (n1: node) (n2: node): bool =
  assert false

let raw_add_node (g: graph) (n: node): unit =
  assert false
let check_node (g: graph) (n: node): bool =
  assert false

(******************************************************************************)
(* The cycle detection algorithm, implemented as an [add_edge] function on
   [graph], which either successfully inserts the edge, or reports a cycle. *)

type visit_backward_result =
  | VisitBackwardCompleted
  | VisitBackwardInterrupted
  | VisitBackwardCyclic

(* Traverse the graph backwards from entries in [stack], looking for [target],
   and marking explored nodes with [mark].

   If a path to [target] is found, return [VisitBackwardCyclic].

   If [fuel] runs out, return [VisitBackwardInterrupted].

   Otherwise, report that the search was complete with [VisitBackwardCompleted].
*)
let rec visit_backward
    (g: graph) (target: node) (mark: mark)
    (fuel: int) (stack: node list):
  visit_backward_result
  =
  (* fuel >= 0 *)
  match stack with
  | [] -> VisitBackwardCompleted
  | node :: stack' ->
    let (stack'', fuel'), continue = ifold (fun y (stack, fuel) ->
      if fuel = 0 then
        (* There is no fuel left *)
        break_with (stack, -1)
      else begin
        if node_eq y target then
          (* A path to [target] has been found *)
          break_with (stack, fuel)
        else if mark_eq (get_mark g y) mark then
          (* This node has already been visited, skip it *)
          continue_with (stack, fuel - 1)
        else begin
          set_mark g y mark;
          continue_with (y :: stack, fuel - 1)
        end
      end
    ) (incoming g node) (stack', fuel)
    in
    if not continue then
      if fuel' = -1 then VisitBackwardInterrupted else VisitBackwardCyclic
    else
      visit_backward g target mark fuel' stack''

type backward_traversal_result =
  | BackwardForward of int * mark
  | BackwardCyclic
  | BackwardCompleted

(* The whole backwards traversal phase (Step 2 of the algorithm). Explores the
   graph backwards starting from [v], and looking for [w].
   This function mainly calls [visit_backward] and does some post-processing.

   If [w] is found, return [BackwardCyclic].

   If [w] is not found and the algorithm should continue with the forward
   traversal phase, return [BackwardForward (new_w_level, visited)], where
   [new_w_level] is the level at which [w] needs to be put, and [visited]
   is the mark of nodes that have been visited during the traversal.

   If [w] is not found and the algorithm should directly skip to the last step,
   return [BackwardCompleted].
*)
let backward_traversal
    (fuel: int)
    (g: graph) (v: node) (w: node):
  backward_traversal_result
  =
  let mark = get_fresh_mark g in
  let v_level = get_level g v in
  set_mark g v mark;
  match visit_backward g w mark fuel [v] with
  | VisitBackwardCyclic -> BackwardCyclic
  | VisitBackwardInterrupted ->
    (* w_level < v_level + 1 *)
    BackwardForward (v_level + 1, mark)
  | VisitBackwardCompleted ->
    let w_level = get_level g w in
    if w_level = v_level then
      BackwardCompleted
    else
      (* w_level < v_level *)
      BackwardForward (v_level, mark)

type forward_traversal_result =
  | ForwardCyclic
  | ForwardCompleted

(* Traverse the graph forwards. [stack] contains the current working set of
   nodes; these are at level [new_level] but their neighbors have not been yet
   all visited.

   Only follow edges that point to nodes with a smaller level, but update the
   incoming edges sets for all nodes encountered.

   If a node that has been visited during the backward traversal phase is
   encountered, return [ForwardCyclic]. Otherwise, return [ForwardCompleted]. *)
let rec visit_forward
    (g: graph) (new_level: int) (visited_backward: mark)
    (stack: node list):
  forward_traversal_result
  =
  match stack with
  | [] -> ForwardCompleted
  | x :: stack' ->
    let stack'', continue = ifold (fun y stack ->
      if mark_eq visited_backward (get_mark g y) then
        (* We found a path to a marked node *)
        break_with stack
      else begin
        let y_level = get_level g y in
        if y_level < new_level then begin
          set_level g y new_level;
          set_incoming_singleton g y x;
          continue_with (y :: stack)
        end else if y_level = new_level then begin
          add_incoming g y x;
          continue_with stack
        end else (* y_level > new_level *)
          continue_with stack
      end
    ) (outgoing g x) stack'
    in
    if not continue then ForwardCyclic
    else visit_forward g new_level visited_backward stack''

(* The whole forward traversal phase (Step 3 of the algorithm). Explores the
   graph forwards starting from [w], updating the levels and incoming edges
   sets.

   This function is a simple wrapper over [visit_forward].
*)
let forward_traversal
    (g: graph) (w: node) (new_w_level: int) (visited_backward: mark):
  forward_traversal_result
  =
  clear_incoming g w;
  set_level g w new_w_level;
  visit_forward g new_w_level visited_backward [w]


(* The core of the algorithm, wrapping up the previous phases.

   This efficiently checks if there is a path from [w] to [v].
   If there is none, then it is safe to add the edge [(v, w)] to the graph. *)
let check_path (g: graph) (v: node) (w: node): bool =
  if node_eq v w then true
  else if get_level g w > get_level g v then
    (* There cannot be a path from [w] to [v], as levels form a
       pseudo-lexicographic ordering: edges always go to equal or increasing
       levels. *)
    false
  else begin
    (* Explore backwards, starting from the destination [y], and following
       incoming edges at the same level. *)
    match backward_traversal (get_level g v) g v w with
    | BackwardCyclic -> true
    | BackwardCompleted -> false
    | BackwardForward (new_level, visited_backward) ->
      (* Explore forwards, starting from the source [x], and following outgoing
         edges. *)
      match forward_traversal g w new_level visited_backward with
      | ForwardCyclic -> true
      | ForwardCompleted -> false
  end

type add_edge_result =
  | Ok
  | Cycle

(* The whole algorithm.

   If [add_edge g e1 e2] returns [Ok], the edge (e1, e2) has been added to the
   graph [g], and [g] remains acyclic.

   If [add_edge g e1 e2] returns [Cycle], adding the edge (e1, e2) would create
   a cycle. *)
let add_edge (g: graph) (v: node) (w: node) =
  if check_edge g v w then
    (* The edge is already present in the graph *)
    Ok
  else if check_path g v w then
    (* Adding the edge [(v, w)] would create a cycle *)
    Cycle
  else begin
    (* It is safe to add the edge. *)
    raw_add_edge g v w;
    Ok
  end

let add_node (g: graph) (v: node) =
  if check_node g v then
    (* TODO: or fail instead? *)
    ()
  else
    raw_add_node g v
