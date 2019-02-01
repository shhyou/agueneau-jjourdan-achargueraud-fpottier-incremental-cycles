(* This implements the algorithm of incremental cycle detection described in
   Section 2 of the following paper:

   A New Approach to Incremental Cycle Detection and Related Problems

   Bender, M. A., Fineman, J. T., Gilbert, S., & Tarjan, R. E. (2015).

   https://dl.acm.org/citation.cfm?id=2756553
*)

(* TODO
   - Generalize the structure for the accumulator of vertices to explore, for
   graph traversal functions. Currently this is a list (used as a stack), which
   makes the traversal a DFS, but it could be any bag-like structure (e.g. a
   Queue for a BFS). Being able to try different bag-like structures will be
   useful to make experiments. In particular JHJ wonders if using a Queue would
   be a good idea as graphs are likely to contain "hubs" (vertices with a lot of
   successors).
*)

(******************************************************************************)

type 'a interruptible_fold_step =
  | Break of 'a
  | Continue of 'a

(* Interruptible fold_left.

   At each step, the client function decides whether it wants to continue (by
   using [Continue new_accumulator]) or stop (by using [Break return_value]).

   Ultimately, [interruptible_fold] returns either the last accumulator or the
   value returned by [Break], along with a boolean indicating whether it was
   interrupted prematurely.
*)
let rec interruptible_fold f l acc =
  match l with
  | [] -> (acc, false)
  | x :: xs ->
    match f x acc with
    | Continue acc -> interruptible_fold f xs acc
    | Break acc -> (acc, true)

(******************************************************************************)
(* The implementation of the algorithm only depends on an abstract graph
   structure, assuming it provides the following types and functions. *)

type mark = int
type graph = {
    mutable next_mark : mark
}
type vertex = {
    mutable outgoing : vertex list;
    mutable incoming : vertex list;
    mutable mark : mark;
    mutable level : int
}

let new_mark (g: graph): mark =
  let res = g.next_mark in
  g.next_mark <- res + 1;
  res

let vertex_eq (n1: vertex) (n2: vertex): bool =
  n1 == n2
let is_marked (g: graph) (n: vertex) (m: mark): bool =
  n.mark = m
let set_mark (g: graph) (n: vertex) (m: mark): unit =
  n.mark <- m
let get_level (g: graph) (n: vertex): int =
  n.level
let set_level (g: graph) (n: vertex) (l: int): unit =
  n.level <- l

let get_incoming (g: graph) (n: vertex): vertex list =
  n.incoming
let clear_incoming (g: graph) (n: vertex): unit =
  n.incoming <- []

let add_incoming (g: graph) (n1: vertex) (n2: vertex): unit =
  n1.incoming <- n2::n1.incoming
let set_incoming_singleton (g: graph) (n1: vertex) (n2: vertex): unit =
  n1.incoming <- [n2]

let get_outgoing (g: graph) (n: vertex): vertex list =
  n.outgoing

let raw_add_edge (g: graph) (n1: vertex) (n2: vertex): unit =
  n1.outgoing <- n2::n1.outgoing;
  if n1.level = n2.level then n2.incoming <- n1::n2.incoming

let raw_add_vertex (g: graph) (n: vertex): unit =
  ()

(* These two functions are not directly called by the algorithm, but
   the client needs them in order to interact with it. *)

let new_graph (): graph =
  { next_mark = 0 }

let new_vertex (): vertex =
  { outgoing = [];
    incoming = [];
    mark = -1;
    level = 0 }

(******************************************************************************)
(* The cycle detection algorithm, implemented as an [add_edge] function on
   [graph], which either successfully inserts the edge, or reports a cycle. *)

type visit_backward_result =
  | VisitBackwardCompleted
  | VisitBackwardInterrupted
  | VisitBackwardCyclic

(* Traverse the graph backwards from entries in [stack], looking for [target],
   and marking explored vertices with [mark].

   If a path to [target] is found, return [VisitBackwardCyclic].

   If [fuel] runs out, return [VisitBackwardInterrupted].

   Otherwise, report that the search was complete with [VisitBackwardCompleted].
*)
let rec visit_backward
    (g: graph) (target: vertex) (mark: mark)
    (fuel: int) (stack: vertex list):
  visit_backward_result
  =
  (* fuel >= 0 *)
  match stack with
  | [] -> VisitBackwardCompleted
  | vertex :: stack ->
    let (stack, fuel), interrupted = interruptible_fold (fun y (stack, fuel) ->
      if fuel = 0 then
        (* There is no fuel left *)
        Break (stack, -1)
      else begin
        if vertex_eq y target then
          (* A path to [target] has been found *)
          Break (stack, fuel)
        else if is_marked g y mark then
          (* This vertex has already been visited, skip it *)
          Continue (stack, fuel - 1)
        else begin
          set_mark g y mark;
          Continue (y :: stack, fuel - 1)
        end
      end
    ) (get_incoming g vertex) (stack, fuel)
    in
    if interrupted then
      if fuel = -1 then VisitBackwardInterrupted else VisitBackwardCyclic
    else
      visit_backward g target mark fuel stack

type backward_search_result =
  | BackwardForward of int * mark
  | BackwardCyclic
  | BackwardAcyclic

(* The whole backwards search phase (Step 2 of the algorithm). Explores the
   graph backwards starting from [v], and looking for [w].
   This function mainly calls [visit_backward] and does some post-processing.

   If [w] is found, return [BackwardCyclic].

   If [w] is not found and the algorithm should continue with the forward
   search phase, return [BackwardForward (new_w_level, visited)], where
   [new_w_level] is the level at which [w] needs to be put, and [visited]
   is the mark of vertices that have been visited during the search.

   If [w] is not found and the algorithm should directly skip to the last step,
   return [BackwardAcyclic].
*)
let backward_search
    (fuel: int)
    (g: graph) (v: vertex) (w: vertex):
  backward_search_result
  =
  let mark = new_mark g in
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
      BackwardAcyclic
    else
      (* w_level < v_level *)
      BackwardForward (v_level, mark)

type forward_search_result =
  | ForwardCyclic
  | ForwardCompleted

(* Traverse the graph forwards. [stack] contains the current working set of
   vertices; these are at level [new_level] but their neighbors have not been
   yet all visited.

   Only follow edges that point to vertices with a smaller level, but update the
   incoming edges sets for all vertices encountered.

   If a vertex that has been visited during the backward search phase is
   encountered, return [ForwardCyclic]. Otherwise, return [ForwardCompleted]. *)
let rec visit_forward
    (g: graph) (new_level: int) (visited: mark)
    (stack: vertex list):
  forward_search_result
  =
  match stack with
  | [] -> ForwardCompleted
  | x :: stack ->
    let stack, interrupted = interruptible_fold (fun y stack ->
      if is_marked g y visited then
        (* We found a path to a marked vertex *)
        Break stack
      else begin
        let y_level = get_level g y in
        if y_level < new_level then begin
          set_level g y new_level;
          set_incoming_singleton g y x;
          Continue (y :: stack)
        end else if y_level = new_level then begin
          add_incoming g y x;
          Continue stack
        end else (* y_level > new_level *)
          Continue stack
      end
    ) (get_outgoing g x) stack
    in
    if interrupted then ForwardCyclic
    else visit_forward g new_level visited stack

(* The whole forward search phase (Step 3 of the algorithm). Explores the
   graph forwards starting from [w], updating the levels and incoming edges
   sets.

   This function is a simple wrapper over [visit_forward].
*)
let forward_search
    (g: graph) (w: vertex) (new_w_level: int) (visited: mark):
  forward_search_result
  =
  clear_incoming g w;
  set_level g w new_w_level;
  visit_forward g new_w_level visited [w]


type add_edge_result =
  | EdgeAdded
  | EdgeCreatesCycle

(* The core of the algorithm, wrapping up the previous phases.

   This efficiently checks if there is a path from [w] to [v].
   If there is none, then it adds the edge [(v, w)] to the graph. *)
let add_edge_or_detect_cycle (g: graph) (v: vertex) (w: vertex) =
  let succeed () = (raw_add_edge g v w; EdgeAdded) in
  if vertex_eq v w then
    EdgeCreatesCycle
  else if get_level g w > get_level g v then
    (* There cannot be a path from [w] to [v], as levels form a
       pseudo-lexicographic ordering: edges always go to equal or increasing
       levels. *)
    succeed ()
  else match backward_search (get_level g v) g v w with
    | BackwardCyclic -> EdgeCreatesCycle
    | BackwardAcyclic -> succeed ()
    | BackwardForward (new_level, visited) ->
      match forward_search g w new_level visited with
      | ForwardCyclic -> EdgeCreatesCycle
      | ForwardCompleted -> succeed ()

let add_vertex (g: graph) (v: vertex) =
  raw_add_vertex g v
