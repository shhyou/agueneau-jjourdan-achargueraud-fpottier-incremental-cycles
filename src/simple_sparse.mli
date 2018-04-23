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

module Make (Entry : Entry) : sig
  type graph
  val create_graph : unit -> graph

  type add_edge_result = Ok | Cycle
  val add_edge : graph -> Entry.T.t -> Entry.T.t -> add_edge_result
end
