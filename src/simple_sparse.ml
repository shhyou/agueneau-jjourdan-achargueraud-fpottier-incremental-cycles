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

  let add (r: 'a t) (k: Entry.t) (v: 'a) =
    r := (k, v) :: !r

  let find (r: 'a t) (k: Entry.t): 'a option =
    let rec loop = function
      | (k', v') :: xs ->
        if Entry.equal k k' then Some v'
        else loop xs
      | [] -> None
    in
    loop !r

  let fold (f: Entry.t -> 'a -> 'acc -> 'acc) (r: 'a t) (acc: 'acc): 'acc =
    List.fold_left (fun acc (k, v) -> f k v acc) acc !r
end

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

(* A node in the graph. Eath [node] record wraps an [Entry.t] and provides
   additionnal metadata (such as level and mark). There cannot be two different
   [node] records for the same [entry]. *)
type node = {
  entry : Entry.t;
  mutable level : int;
  mutable mark : mark;

  (* There is an asymmetry between the types of [outgoing] and [incoming],
     which may seem surprising.

     At the logical level, both denote a set of [node]. However, they are
     not used exactly in the same way.

     - For [incoming], we only need to append and traverse the set, so a
     list is fine.

     - For [outgoing], we additionally need to be able to check if a value
     is in the set in constant time, to check if an arc is already present
     in the graph in [insert_arc] (if we do not check, we can have duplicate
     edges, which breaks the amortized complexity).

     One solution would be to simultaneously define [node] and a hashset on
     [node]s using recursive modules. However we do not have support for
     recursive modules in our verification tool.

     The solution we choose here is to re-use [ETbl] to simulate a
     hashset. This also allows us to break the module-level recursion, at
     the cost of an extra indirection per lookup: an extra lookup in the
     [nodes] table (a field of [graph], defined below) is needed to get the
     [node] corresponding to an entry found in [outgoing]. *)
  mutable outgoing : unit ETbl.t;

  (* Incoming edges _only from nodes at the same level_. *)
  mutable incoming : node list;
}

let node_eq n1 n2 = Entry.equal n1.entry n2.entry

type graph = {
  nodes : node ETbl.t;

  mutable nb_nodes : int;
  mutable nb_edges : int;

  (* Global counter used to allocate fresh marks. Its current value is the
     next fresh mark. *)
  mutable fresh_mark : mark;
}

let delta (nb_nodes: int) (nb_edges: int): int =
  (* int_of_float
   *   (min
   *      (float_of_int nb_edges ** 0.5)
   *      (float_of_int nb_nodes ** (2. /. 3.))) *)
  failwith "TODO"

let get_delta (g: graph): int =
  delta g.nb_nodes g.nb_edges

let create_graph (): graph = {
  nodes = ETbl.create ();
  nb_nodes = 0;
  nb_edges = 0;
  fresh_mark = 0;
}

let get_fresh_mark (g: graph): mark =
  let fresh_mark = g.fresh_mark in
  g.fresh_mark <- g.fresh_mark + 1;
  fresh_mark

let add_node (g: graph) (e: Entry.t): node =
  let new_node = {
    entry = e;
    level = 1;
    (* We have the invariant that marks of nodes in the graph are less than
       [g.fresh_mark]. Since [fresh_mark] is initially 0 and only increases,
       it is safe to use [-1] as a mark for new nodes. *)
    mark = -1;
    outgoing = ETbl.create ();
    incoming = [];
  } in
  ETbl.add g.nodes e new_node;
  g.nb_nodes <- g.nb_nodes + 1;
  new_node

(* Some boilerplate, to implement a common Graph signature *)
let get_mark (_: graph) (n: node): mark = n.mark
let set_mark (_: graph) (n: node) (m: mark) = n.mark <- m
let get_level (_: graph) (n: node): int = n.level
let set_level (_: graph) (n: node) (l: int) = n.level <- l
let incoming (_: graph) (n: node): node list = n.incoming
let clear_incoming (_: graph) (n: node) = n.incoming <- []
let add_incoming (_: graph) (n: node) (x: node) = n.incoming <- x :: n.incoming
let set_incoming_singleton (_: graph) (n: node) (x: node) =
  n.incoming <- [x]

(* Returns the node corresponding to an entry. If there is already one in the
   graph, return it. Otherwise, create a new node for this entry and return
   it. *)
let node_of_entry (g: graph) (e: Entry.t): node =
  match ETbl.find g.nodes e with
  | Some x -> x
  | None -> add_node g e

(* Helper that returns the list of outgoing edges [(n1, n2)] for a node [n1]. *)
let outgoing_edges (g: graph) (n1: node): (node * node) list =
  ETbl.fold (fun (e2: Entry.t) () acc ->
    let n2 = node_of_entry g e2 in
    (n1, n2) :: acc
  ) n1.outgoing []

(* This is "unsafe" since it does not check for cycles: this is the whole point
   of the whole algorithm, which implements [add_edge]. *)
let unsafe_add_edge (g: graph) (n1: node) (n2: node) =
  ETbl.add n1.outgoing n2.entry ();
  g.nb_edges <- g.nb_edges + 1;
  if n1.level = n2.level then
    n2.incoming <- n1 :: n2.incoming

(* Check if an edge is present in the graph. *)
let check_edge (g: graph) (n1: node) (n2: node) =
  ETbl.find n1.outgoing n2.entry = Some ()


(******************************************************************************)
(* The code below only depends on the graph structure assuming the following
   signature: *)

(*
module type Graph = sig
  type graph
  type node
  type mark

  val get_delta : graph -> int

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

  val node_of_entry : graph -> Entry.t -> node
  val outgoing_edges : graph -> node -> (node * node) list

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
  let fuel = fuel - 1 in
  if fuel < 0 then VB_Timeout
  else match stack with
    | [] -> VB_Complete
    | node :: stack' ->
      if node_eq node target then VB_Found
      else if mark_eq (get_mark g node) mark then
        visit_backward g target mark fuel stack'
      else begin
        set_mark g node mark;
        visit_backward g target mark fuel (incoming g node @ stack')
      end

type backward_traversal_result =
  | B_Continue of (node -> bool)
  | B_Found
  | B_Done

(* The whole backwards traversal phase (Step 2 of the algorithm). Explores the
   graph backwards starting from [v], and looking for [w].
   This function mainly calls [visit_backward] and does some post-processing.

   If [w] is found, return [B_Found].

   If [w] is not found and the algorithm should continue with the forward
   traversal phase, return [B_Continue visited], where [visited] denotes the set
   of nodes visited during the backwards traversal phase.

   If [w] is not found and the algorithm should directly skip to the last step,
   return [B_Done].
*)
let backward_traversal
    (g: graph) (v: node) (w: node):
  backward_traversal_result
  =
  let mark = get_fresh_mark g in
  let delta = get_delta g in
  match visit_backward g w mark delta [v] with
  | VB_Found -> B_Found
  | VB_Timeout ->
    let w_level = get_level g w in
    let v_level = get_level g v in
    assert (w_level < v_level + 1);
    set_level g w (v_level + 1);
    clear_incoming g w;
    B_Continue (fun node -> node_eq node v)
  | VB_Complete ->
    let w_level = get_level g w in
    let v_level = get_level g v in
    if w_level = v_level then
      B_Done
    else begin
      assert (w_level < v_level);
      set_level g w v_level;
      clear_incoming g w;
      B_Continue (fun node -> mark_eq (get_mark g node) mark)
    end

type forward_traversal_result =
  | F_FoundPath
  | F_Done

(* Traverse the graph forwards, collecting edges to account for in [stack].
   Only follow edges that point to nodes with a smaller level, but update the
   incoming edges sets for all nodes encountered.

   If a node that has been visited during the backward traversal phase is
   encountered, return [F_FoundPath]. Otherwise, return [F_Done]. *)
let rec visit_forward
    (g: graph) (visited_backward: node -> bool)
    (stack: (node * node) list):
  forward_traversal_result
  =
  match stack with
  | [] -> F_Done
  | (x, y) :: stack' ->
    if visited_backward y then
      F_FoundPath
    else begin
      let x_level = get_level g x in
      let y_level = get_level g y in
      if x_level = y_level then begin
        add_incoming g y x;
        visit_forward g visited_backward stack'
      end else if x_level > y_level then begin
        set_level g y x_level;
        set_incoming_singleton g y x;
        visit_forward g visited_backward
          (outgoing_edges g y @ stack')
      end else begin
        (* TEMPORARY Can this happen? For the moment, simply drop the edge and
           continue *)
        visit_forward g visited_backward stack'
      end
    end

(* The whole forward traversal phase (Step 3 of the algorithm). Explores the
   graph forwards starting from [w], updating the levels and incoming edges
   sets.

   This function is a simple wrapper over [visit_forward].
*)
let forward_traversal (g: graph) (w: node) (visited_backward: node -> bool):
  forward_traversal_result
  =
  visit_forward g visited_backward (outgoing_edges g w)


(* The core of the algorithm, wrapping up the previous phases.

   This efficiently checks if there is a path from [x] to [y].
   If there is none, then it is safe to add the edge [(y, x)] to the graph. *)
let exists_path (g: graph) (x: node) (y: node): bool =
  if (get_level g x) > (get_level g y) then
    (* There cannot be a path from [x] to [y], as levels form a
       pseudo-lexicographic ordering: edges always go to equal or increasing
       levels. *)
    false
  else begin
    (* Explore backwards, starting from the destination [y], and following
       incoming edges at the same level. *)
    match backward_traversal g y x with
    | B_Found -> true
    | B_Done -> false
    | B_Continue visited_backward ->
      (* Explore forwards, starting from the source [x], and following outgoing
         edges. *)
      match forward_traversal g x visited_backward with
      | F_FoundPath -> true
      | F_Done -> false
  end

type add_edge_result =
  | Ok
  | Cycle

(* The whole algorithm.

   If [add_edge g e1 e2] returns [Ok], the edge (e1, e2) has been added to the
   graph [g], and [g] remains acyclic.

   If [add_edge g e1 e2] returns [Cycle], [g] has not been modified, and
   adding the edge (e1, e2) would make create a cycle. *)
let add_edge (g: graph) (e1: Entry.t) (e2: Entry.t) =
  let v = node_of_entry g e1 in
  let w = node_of_entry g e2 in

  if check_edge g v w then
    (* The edge is already present in the graph *)
    Ok
  else if exists_path g w v then
    (* Adding the edge [(v, w)] would create a cycle *)
    Cycle
  else begin
    (* It is safe to add the edge. *)
    unsafe_add_edge g v w;
    Ok
  end
