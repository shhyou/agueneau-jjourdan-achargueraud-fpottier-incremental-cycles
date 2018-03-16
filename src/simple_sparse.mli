module type Entry = sig
  type t
  val equal : t -> t -> bool
  val hash : t -> int
end

module Make (Entry : Entry) : sig
  type graph
  val create_graph : unit -> graph

  type add_edge_result = Ok | Cycle
  val add_edge : graph -> Entry.t -> Entry.t -> add_edge_result
end
