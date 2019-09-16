open Cycles_lib
open! Cycles_lib.Utils
open Js_of_ocaml_tyxml.Tyxml_js
open Js_of_ocaml_lwt
open Lwt.Infix
module RList = ReactiveData.RList

(* -------------- *)
(* Document *)

let st = Controls.create_st ()

let () =
  let main = Js_of_ocaml.Dom_html.getElementById "main" in
  Lwt.async (fun _ ->
    Lwt_js_events.domContentLoaded () >>= fun _ ->
    main##appendChild (To_dom.of_node (Controls.main_elt st)) |> ignore;
    SpaceAllocator.update_wh st.manager.view.space;
    Lwt.join [
      SpaceAllocator.follow_resize st.manager.view.space;
      Controls.run st
    ]
  );
