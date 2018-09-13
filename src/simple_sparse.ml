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
(* For the time being, we avoid using functors and provide dummy implementations
   for what will be functor arguments.

   [Entry.t] is the type that is associated with nodes in the graph.
   [ETbl.t] is a map with [Entry.t] as keys.
*)

module Entry = struct
  type t = int
  let equal = (=)
end

(* Entry-indexed map *)
(* The actual implementation of this would be something like Hashtbl. *)
module ETbl = struct
  type 'a t = (int * 'a) list ref

  let create () : 'a t = ref []

  let set (r: 'a t) (k: Entry.t) (v: 'a) =
    (* this leaks memory *)
    r := (k, v) :: !r

  let get (r: 'a t) (k: Entry.t): 'a =
    let rec loop = function
      | (k', v') :: xs ->
        if Entry.equal k k' then v'
        else loop xs
      | [] -> assert false
    in
    loop !r

  let mem (r: 'a t) (k: Entry.t): bool =
    let rec loop = function
      | (k', _) :: xs ->
        if Entry.equal k k' then true
        else loop xs
      | [] -> false
    in
    loop !r

  (* let fold (f: Entry.t -> 'a -> 'acc -> 'acc) (r: 'a t) (acc: 'acc): 'acc = *)
  (*   List.fold_left (fun acc (k, v) -> f k v acc) acc !r *)

  let sort_uniq _ = failwith "dummy"

  let keys (r: 'a t): Entry.t list =
    sort_uniq (List.map fst !r)
end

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
(* The graph structure.

   This could also be abstracted from the code of the algorithm itself. *)

(* The type for marking nodes while traversing the graph.

   When doing a graph traversal, one usually only needs two or three different
   values for [mark]. However, since this is an incremental algorithm,
   multiple traversals are going to happen, and we want to make sure the marks
   of a traversal do not interfere with later traversals.

   One solution would be to clean-up after a traversal by un-marking the
   nodes.

   An other approach, that we adopt here, is to have a source of "fresh marks"
   (here, an integer that gets incremented). Each traversal allocates a fresh
   mark. If a node has a different mark than the current one, then it has not
   been marked by the current traversal.

   One can wonder if the global counter of marks could overflow. In general,
   this is possible (and one could solve this problem by using GC-allocated
   pointers as marks instead of integers). However, this is not possible for
   the code below: a single fresh mark is allocated for each edge insertion --
   therefore, the graph structure will consume all memory long before the mark
   counter overflows. *)
type mark = int

let mark_eq : int -> int -> bool = (=)

(* A node of the graph is an [Entry.t], with the additional invariant that it
   must be in the domain of the tables of the [graph] type below (level, mark,
   ...). *)
type node = Entry.t

let node_eq = Entry.equal

(* A hashset of nodess, encoded using a hashtable. *)
type node_set = unit ETbl.t

type graph = {
  level : int ETbl.t;
  mark : mark ETbl.t;
  outgoing : node_set ETbl.t;
  (* Instead of a [node list ETbl.t], this could be a [node_set ETbl.t] as
     well. However in practice we do not need constant time lookup, only to add
     an incoming edge, and iterate on the set of incoming edges.

     So for the time being we use a list. *)
  incoming : node list ETbl.t;

  (* Global counter used to allocate fresh marks. Its current value is the
     next fresh mark. *)
  mutable fresh_mark : mark;
}

let create_graph (): graph = {
  level = ETbl.create ();
  mark = ETbl.create ();
  outgoing = ETbl.create ();
  incoming = ETbl.create ();
  fresh_mark = 0;
}

let get_fresh_mark (g: graph): mark =
  let fresh_mark = g.fresh_mark in
  g.fresh_mark <- g.fresh_mark + 1;
  fresh_mark

(* Registers an entry as a node of the graph. *)
let add_node (g: graph) (e: Entry.t): node =
  ETbl.set g.level e 1;
  (* We have the invariant that marks of nodes in the graph are less than
     [g.fresh_mark]. Since [fresh_mark] is initially 0 and only increases,
     it is safe to use [-1] as a mark for new nodes. *)
  ETbl.set g.mark e (-1);
  ETbl.set g.outgoing e (ETbl.create ());
  ETbl.set g.incoming e [];
  e

(* Returns the node corresponding to an entry.

   With this particular implementation, a node is simply an entry that is "in
   the domain" of the graph. So we only need (if needed) to register the entry
   in the graph, i.e. make sure it is in the domain of the various maps. *)
let node_of_entry (g: graph) (e: Entry.t): node =
  if ETbl.mem g.level e then e
  else add_node g e

(* Some boilerplate, to implement a common Graph signature *)
let get_mark (g: graph) (n: node): mark = ETbl.get g.mark n
let set_mark (g: graph) (n: node) (m: mark) = ETbl.set g.mark n m
let get_level (g: graph) (n: node): int = ETbl.get g.level n
let set_level (g: graph) (n: node) (l: int) = ETbl.set g.level n l
let incoming (g: graph) (n: node): node list = ETbl.get g.incoming n
let clear_incoming (g: graph) (n: node) = ETbl.set g.incoming n []
let add_incoming (g: graph) (n: node) (x: node) =
  ETbl.set g.incoming n (x :: (incoming g n))
let set_incoming_singleton (g: graph) (n: node) (x: node) =
  ETbl.set g.incoming n [x]

(* Helper that returns the list of outgoing edges [(n1, n2)] for an entry [n1]. *)
(* let outgoing_edges (g: graph) (n1: node): (node * node) list = *)
(*   let outgoing = ETbl.get g.outgoing n1 in *)
(*   ETbl.fold (fun (n2: Entry.t) () acc -> *)
(*     (n1, n2) :: acc *)
(*   ) outgoing [] *)

(* let fold_outgoing (g: graph) (x: node) (acc: 'a) (f: node -> 'a -> 'a): 'a =
 *   ETbl.fold (fun (y: node) () acc -> f y acc) (ETbl.get g.outgoing x) acc *)

(* "Unconventional" order of arguments, to match the generic Fold
   specification defined in CFIteration *)
(* let fold_outgoing (f: node -> 'a -> 'a) ((g, x): graph * node) (acc: 'a) : 'a = *)
(*   ETbl.fold (fun (y: node) () acc -> f y acc) (ETbl.get g.outgoing x) acc *)

let outgoing (g: graph) (x: node): node list =
  ETbl.keys (ETbl.get g.outgoing x)

(* This is "unsafe" since it does not check for cycles: this is the whole point
   of the whole algorithm, which implements [add_edge]. *)
let unsafe_add_edge (g: graph) (n1: node) (n2: node) =
  let outgoing = ETbl.get g.outgoing n1 in
  ETbl.set outgoing n2 ();
  if get_level g n1 = get_level g n2 then
    add_incoming g n2 n1

(* Check if an edge is present in the graph. *)
let check_edge (g: graph) (n1: Entry.t) (n2: Entry.t) =
  let outgoing = ETbl.get g.outgoing n1 in
  ETbl.mem outgoing n2


(******************************************************************************)
(* The code below only depends on the graph structure assuming the following
   signature: *)

(*
module type Graph = sig
  type graph
  type node
  type mark

  val get_fresh_mark : graph -> mark
  val mark_eq : mark -> mark -> bool

  val node_eq : node -> node -> bool
  val get_mark : graph -> node -> mark
  val set_mark : graph -> node -> mark -> unit
  val get_level : graph -> node -> int
  val set_level : graph -> node -> int -> unit

  val incoming : graph -> node -> node list
  val clear_incoming : graph -> node -> unit
  val add_incoming : graph -> node -> node -> unit
  val set_incoming_singleton : graph -> node -> node -> unit

  (* val node_of_entry : graph -> Entry.t -> node *)
  (* val outgoing_edges : graph -> node -> (node * node) list *)
  (* val fold_outgoing : (node -> 'acc -> 'acc) -> graph * node -> 'acc -> 'acc *)
  val outgoing : graph -> node -> node list

  val unsafe_add_edge : graph -> node -> node -> unit
  val check_edge : graph -> node -> node -> bool
end
*)

(* This can be checked by wrapping the code below with:

module Make (G: Graph) = struct
  open G
  ...
end
*)

(******************************************************************************)
(* The cycle detection algorithm, implemented as an [add_edge] function on
   [graph], which either successfully inserts the edge, or reports a cycle. *)

type visit_backward_result =
  | VB_Complete
  | VB_Timeout
  | VB_Found

(* Traverse the graph backwards from entries in [stack], looking for [target],
   and marking explored nodes with [mark].

   If a path to [target] is found, return [VB_Found].

   If [fuel] runs out, report a timeout.

   Otherwise, report that the search was complete. *)

let rec visit_backward
    (g: graph) (target: node) (mark: mark)
    (fuel: int) (stack: node list):
  visit_backward_result
  =
  (* fuel >= 0 *)
  match stack with
  | [] -> VB_Complete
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
      if fuel' = -1 then VB_Timeout
      else VB_Found
    else
      visit_backward g target mark fuel' stack''

type backward_traversal_result =
  | B_Continue of int * mark
  | B_Found
  | B_Done

(* The whole backwards traversal phase (Step 2 of the algorithm). Explores the
   graph backwards starting from [v], and looking for [w].
   This function mainly calls [visit_backward] and does some post-processing.

   If [w] is found, return [B_Found].

   If [w] is not found and the algorithm should continue with the forward
   traversal phase, return [B_Continue (new_w_level, visited)], where
   [new_w_level] is the level at which [w] needs to be put, and [visited]
   is the mark of nodes that have been visited during the traversal.

   If [w] is not found and the algorithm should directly skip to the last step,
   return [B_Done].
*)
let backward_traversal
    (g: graph) (v: node) (w: node):
  backward_traversal_result
  =
  let mark = get_fresh_mark g in
  let v_level = get_level g v in
  set_mark g v mark;
  match visit_backward g w mark v_level [v] with
  | VB_Found -> B_Found
  | VB_Timeout ->
    (* w_level < v_level + 1 *)
    B_Continue (v_level + 1, mark)
  | VB_Complete ->
    let w_level = get_level g w in
    if w_level = v_level then
      B_Done
    else begin
      (* w_level < v_level *)
      B_Continue (v_level, mark)
    end

type forward_traversal_result =
  | F_FoundPath
  | F_Done

(* Traverse the graph forwards. [stack] contains the current working set of
   nodes; these are at level [new_level] but their neighbors have not been yet
   all visited.

   Only follow edges that point to nodes with a smaller level, but update the
   incoming edges sets for all nodes encountered.

   If a node that has been visited during the backward traversal phase is
   encountered, return [F_FoundPath]. Otherwise, return [F_Done]. *)
let rec visit_forward
    (g: graph) (new_level: int) (visited_backward: mark)
    (stack: node list):
  forward_traversal_result
  =
  match stack with
  | [] -> F_Done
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
    if not continue then F_FoundPath
    else visit_forward g new_level visited_backward stack''

(* The whole forward traversal phase (Step 3 of the algorithm). Explores the
   graph forwards starting from [w], updating the levels and incoming edges
   sets.

   This function is a simple wrapper over [visit_forward].
*)
let forward_traversal
    (g: graph) (v: node) (w: node) (new_w_level: int) (visited_backward: mark):
  forward_traversal_result
  =
  clear_incoming g w;
  set_level g w new_w_level;
  unsafe_add_edge g v w;
  visit_forward g new_w_level visited_backward [w]


type add_edge_result =
  | Ok
  | Cycle

(* The core of the algorithm, wrapping up the previous phases.

   This efficiently checks if there is a path from [x] to [y].
   If there is none, then it is safe to add the edge [(y, x)] to the graph. *)
let add_edge_nodes (g: graph) (v: node) (w: node): add_edge_result =
  if check_edge g v w then
    (* The edge is already present in the graph *)
    Ok
  else if node_eq v w then begin
    unsafe_add_edge g v w;
    Cycle (* is this redundant? *)
  end
  else if (get_level g w) > (get_level g v) then begin
    (* There cannot be a path from [w] to [v], as levels form a
       pseudo-lexicographic ordering: edges always go to equal or increasing
       levels. *)
    unsafe_add_edge g v w;
    Ok
  end
  else begin
    (* Explore backwards, starting from the destination [v], and following
       incoming edges at the same level. *)
    match backward_traversal g v w with
    | B_Found ->
      unsafe_add_edge g v w;
      Cycle
    | B_Done ->
      unsafe_add_edge g v w;
      Ok
    | B_Continue (new_level, visited_backward) ->
      (* Explore forwards, starting from the source [w], and following outgoing
         edges. *)
      match forward_traversal g v w new_level visited_backward with
      | F_FoundPath -> Cycle
      | F_Done -> Ok
  end

(* The whole algorithm.

   If [add_edge g e1 e2] returns [Ok], the edge (e1, e2) has been added to the
   graph [g], and [g] remains acyclic.

   If [add_edge g e1 e2] returns [Cycle], adding the edge (e1, e2) would make
   create a cycle. *)
(* let add_edge_nodes (g: graph) (v: node) (w: node) = *)
(*   if check_edge g v w then *)
(*     (\* The edge is already present in the graph *\) *)
(*     Ok *)
(*   else if check_path g w v then *)
(*     (\* Adding the edge [(v, w)] would create a cycle *\) *)
(*     Cycle *)
(*   else begin *)
(*     (\* It is safe to add the edge. *\) *)
(*     unsafe_add_edge g v w; *)
(*     Ok *)
(*   end *)

let add_edge (g: graph) (e1: Entry.t) (e2: Entry.t) =
  let v = node_of_entry g e1 in
  let w = node_of_entry g e2 in
  add_edge_nodes g v w
