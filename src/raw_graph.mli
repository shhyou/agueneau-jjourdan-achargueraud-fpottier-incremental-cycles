type mark
type graph
type vertex

val new_mark : graph -> mark

val vertex_eq : vertex -> vertex -> bool

val is_marked : graph -> vertex -> mark -> bool
val set_mark : graph -> vertex -> mark -> unit

val get_level : graph -> vertex -> int
val set_level : graph -> vertex -> int -> unit

val get_incoming : graph -> vertex -> vertex list
val clear_incoming : graph -> vertex -> unit
val add_incoming : graph -> vertex -> vertex -> unit

val get_outgoing : graph -> vertex -> vertex list

val raw_add_edge : graph -> vertex -> vertex -> unit
val raw_add_vertex : graph -> vertex -> unit

(* These two functions are not directly called by the algorithm, but the client
   needs them in order to interact with it. *)

val init_graph : unit -> graph
val new_vertex : unit -> vertex
