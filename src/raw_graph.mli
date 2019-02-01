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
(* TODO: remove *)
val set_incoming_singleton : graph -> vertex -> vertex -> unit

val get_outgoing : graph -> vertex -> vertex list

val raw_add_edge : graph -> vertex -> vertex -> unit
val raw_add_vertex : graph -> vertex -> unit
