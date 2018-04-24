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

module type Entry = sig

  module T : sig
    type t
    val equal : t -> t -> bool
  end

  module Tbl : sig
    type 'a t

    val create : unit -> 'a t
    val add : 'a t -> T.t -> 'a -> unit
    val find : 'a t -> T.t -> 'a option
    val fold : (T.t -> 'a -> 'acc -> 'acc) -> 'a t -> 'acc -> 'acc
  end
end

module Make (Entry : Entry) =
struct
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

  module Node = struct
    type t = {
      entry : Entry.T.t;
      mutable level : int;
      mutable mark : mark;

      (* There is an asymmetry between the types of [outgoing] and [incoming],
         which may seem surprising.

         At the logical level, both denote a set of [Node.t]. However, they are
         not used exactly in the same way.

         - For [incoming], we only need to append and traverse the set, so a
         list is fine.

         - For [outgoing], we additionally need to be able to check if a value
         is in the set in constant time, to check if an arc is already present
         in the graph in [insert_arc] (if we do not check, we can have duplicate
         edges, which breaks the amortized complexity).

         One solution would be to simultaneously define [Node] and a hashset on
         [Node.t]s using recursive modules. However we do not have support for
         recursive modules in our verification tool.

         The solution we choose here is to re-use [Entry.Tbl] to simulate a
         hashset. This also allows us to break the module-level recursion, at
         the cost of an extra indirection per lookup: an extra lookup in the
         [nodes] table (a field of [graph], defined below) is needed to get the
         [Node.t] corresponding to an entry found in [outgoing]. *)
      mutable outgoing : unit Entry.Tbl.t;
      (* Incoming edges _only from nodes at the same level_.
         Updated on the fly by the cycle detection algorithm. *)
      mutable incoming : t list;
    }

    let equal n1 n2 = Entry.T.equal n1.entry n2.entry
  end

  type graph = {
    nodes : Node.t Entry.Tbl.t;

    mutable nb_nodes : int;
    mutable nb_edges : int;

    (* Global counter used to allocate fresh marks. Its current value is the
       next fresh mark. *)
    mutable fresh_mark : mark;

    potential : Tick.account;
  }

  let delta (nb_nodes: int) (nb_edges: int): int =
    int_of_float
      (min
         (float_of_int nb_edges ** 0.5)
         (float_of_int nb_nodes ** (2. /. 3.)))

  let get_delta (g: graph): int =
    delta g.nb_nodes g.nb_edges

  let get_fresh_mark (g: graph) =
    let fresh_mark = g.fresh_mark in
    g.fresh_mark <- g.fresh_mark + 1;
    fresh_mark

  let create_graph (): graph = {
    nodes = Entry.Tbl.create ();
    nb_nodes = 0;
    nb_edges = 0;
    fresh_mark = 0;

    potential = Tick.new_account "global";
  }

  let add_node (account: Tick.account) (g: graph) (e: Entry.T.t): Node.t =
    let new_node = Node.({
      entry = e;
      level = 1;
      (* We have the invariant that marks of nodes in the graph are less than
         [g.fresh_mark]. Since [fresh_mark] is initially 0 and only increases,
         it is safe to use [-1] as a mark for new nodes. *)
      mark = -1;
      outgoing = Entry.Tbl.create ();
      incoming = [];
    }) in
    Entry.Tbl.add g.nodes e new_node;
    g.nb_nodes <- g.nb_nodes + 1;
    Tick.transfer
      account g.potential
      (2 * ((get_delta g) + 2));
    new_node

  (* Returns the node corresponding to an entry. If there is already one in the
     graph, return it. Otherwise, create a new node for this entry and return
     it. *)
  let node_of_entry (account: Tick.account) (g: graph) (e: Entry.T.t): Node.t =
    match Entry.Tbl.find g.nodes e with
    | Some x -> x
    | None -> add_node account g e

  type visit_backward_result =
    | Complete
    | Timeout
    | Cycle

  (* Traverse the graph backwards from entries in [stack], looking for [target],
     and marking explored nodes with [mark].

     If [target] is found, report a cycle.

     If [fuel] runs out, report a timeout.

     Otherwise, report that the search was complete. *)
  let rec visit_backward
      (account: Tick.account)
      (g: graph) (target: Node.t) (mark: mark)
      (fuel: int) (stack: Node.t list):
    visit_backward_result
    =
    Tick.pay account 1;
    if fuel < 0 then Timeout
    else match stack with
      | [] -> Complete
      | node :: stack' ->
        if Node.equal node target then Cycle
        else if node.mark = mark then
          visit_backward account g target mark fuel stack'
        else begin
          node.mark <- mark;
          visit_backward account g target mark (fuel - 1) (node.incoming @ stack')
        end

  type backward_traversal_result =
    | Continue of (Tick.account -> Node.t -> bool)
    | Cycle
    | Done

  (* The whole backwards traversal phase (Step 2 of the algorithm). Explores the
     graph backwards starting from [v], and looking for [w].
     This function mainly calls [visit_backward] and does some post-processing.

     If [w] is found, report a cycle.

     If [w] is not found and the algorithm should continue with the forward
     traversal phase, return [Continue visited], where [visited] denotes the set
     of nodes visited during the backwards traversal phase.

     If [w] is not found an the algorithm should directly skip to the last step,
     return [Done].
  *)
  let backward_traversal
      (account: Tick.account)
      (g: graph) (v: Node.t) (w: Node.t):
    backward_traversal_result
    =
    Tick.pay account 1;
    let mark = get_fresh_mark g in
    let delta = get_delta g in
    match visit_backward account g w mark delta [v] with
    | Cycle -> Cycle
    | Timeout ->
      assert (w.level < v.level + 1);
      (* We get some credits back from the potential function that we do not
         need. Collect them and throw them. *)
      Tick.transfer
        g.potential (Tick.new_account "throw")
        (2 * (v.level + 1 - w.level));
      w.level <- v.level + 1;
      w.incoming <- [];
      Continue (fun account node ->
        (* Tick.pay account 1; *)
        Node.equal node v)
    | Complete when w.level = v.level -> Done
    | Complete when w.level < v.level ->
      w.level <- v.level;
      (* We get some credits back from the potential function that we do not
         need. Collect them and throw them. *)
      Tick.transfer
        g.potential (Tick.new_account "throw")
        (2 * (v.level - w.level));
      w.incoming <- [];
      Continue (fun account node ->
        (* Tick.pay account 1; *)
        node.mark = mark)
    | Complete ->
      assert false

  (* Helper that returns the list of outgoing edges [(n, n')] for a node [n]. *)
  let outgoing_edges
      (account: Tick.account) (g: graph) (n: Node.t):
    (Node.t * Node.t) list
    =
    Entry.Tbl.fold (fun e' () acc ->
      let n' = node_of_entry account g e' in
      (n, n') :: acc
    ) n.outgoing []

  type forward_traversal_result =
    | Cycle
    | Done

  (* Traverse the graph forwards, collecting edges to account for in [stack].
     Only follow edges that point to nodes with a smaller level, but update the
     incoming edges sets for all nodes encountered.

     If a node that has been visited during the backward traversal phase is
     encountered, report a cycle. Otherwise, return [Done]. *)
  let rec visit_forward
      (account: Tick.account)
      (g: graph) (visited_backward: Tick.account -> Node.t -> bool)
      (stack: (Node.t * Node.t) list):
    forward_traversal_result
    =
    Tick.pay account 1;
    match stack with
    | [] -> Done
    | (x, y) :: stack' ->
      if visited_backward account y then
        Cycle
      else if x.level = y.level then begin
        y.incoming <- x :: y.incoming;
        visit_forward account g visited_backward stack'
      end else if x.level > y.level then begin
        Tick.transfer
          g.potential account
          (2 * (x.level - y.level));
        y.level <- x.level;
        y.incoming <- [x];
        visit_forward account g visited_backward
          (outgoing_edges account g y @ stack')
      end else begin
        (* TEMPORARY Can this happen? For the moment, simply drop the edge and
           continue *)
        visit_forward account g visited_backward stack'
      end

  (* The whole forward traversal phase (Step 3 of the algorithm). Explores the
     graph forwards starting from [w], updating the levels and incoming edges
     sets.

     This function is a simple wrapper over [visit_forward].
  *)
  let forward_traversal
      (account: Tick.account)
      (g: graph) (w: Node.t) (visited_backward: Tick.account -> Node.t -> bool):
    forward_traversal_result
    =
    Tick.pay account 1;
    visit_forward account g visited_backward (outgoing_edges account g w)

  (* Step 4 of the algorithm: insert the (n1, n2) edge into the graph. *)
  let insert_arc (g: graph) (n1: Node.t) (n2: Node.t) =
    match Entry.Tbl.find n1.outgoing n2.entry with
    | Some () ->
      (* The edge has already been inserted in the graph *)
      ()
    | None ->
      Entry.Tbl.add n1.outgoing n2.entry ();
      g.nb_edges <- g.nb_edges + 1;
      if n1.level = n2.level then
        n2.incoming <- n1 :: n2.incoming

  type add_edge_result =
    | Ok
    | Cycle

  (* The whole algorithm, wrapping up the 4 phases.

     If [add_edge g e1 e2] returns [Ok], the edge (e1, e2) was added to the
     graph [g], and [g] remains acyclic.

     If [add_edge g e1 e2] returns [Cycle], [g] has not been modified, and
     adding the edge (e1, e2) would make create a cycle. *)
  let add_edge (g: graph) (e1: Entry.T.t) (e2: Entry.T.t) =
    let backward_account = Tick.new_account "backward" in
    let forward_account = Tick.new_account "forward" in
    let add_edge_account = Tick.new_account "add_edge" in

    Tick.receive add_edge_account (4 * (delta (g.nb_nodes + 2) g.nb_edges + 2));

    let v = node_of_entry add_edge_account g e1 in
    let w = node_of_entry add_edge_account g e2 in

    Tick.receive backward_account (2 * (get_delta g) + 3);
    Tick.receive forward_account ((get_delta g) + 3);

    let success () = insert_arc g v w; Ok in
    if v.level < w.level then success ()
    else begin
      match backward_traversal backward_account g v w with
      | Cycle -> Cycle
      | Done -> success ()
      | Continue visited_backward ->
        match forward_traversal forward_account g w visited_backward with
        | Cycle -> Cycle
        | Done -> success ()
    end
end
