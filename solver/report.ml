(* Sorties communes aux binaires : modèle DIMACS et certificat LRAT. Code non vérifié. *)
open Sat_core

let max_var f =
  List.fold_left
    (fun m c -> List.fold_left (fun m l -> max m (abs (Conv.int_of_z l))) m c)
    0 f

let print_model v n =
  let b = Buffer.create 100 in
  let flush_line () =
    if Buffer.length b > 0 then (print_string "v"; print_endline (Buffer.contents b); Buffer.clear b)
  in
  let add x =
    Buffer.add_char b ' ';
    Buffer.add_string b (string_of_int x);
    if Buffer.length b >= 72 then flush_line ()
  in
  for x = 1 to n do
    add (if v (Conv.z_of_int x) then x else - x)
  done;
  add 0;
  flush_line ()

(* Format texte relu par [parse_lrat] : [id lits 0 indices 0] et [id d ids 0]. *)
let write_proof path p =
  let oc = open_out_bin path in
  let item x = output_char oc ' '; output_string oc (string_of_int x) in
  let last = ref 1 in
  List.iter
    (function
      | Add (id, c, hs) ->
          last := Conv.int_of_pos id;
          output_string oc (string_of_int !last);
          List.iter (fun l -> item (Conv.int_of_z l)) c;
          item 0;
          List.iter (fun h -> item (Conv.int_of_pos h)) hs;
          item 0;
          output_char oc '\n'
      | Del ids ->
          output_string oc (string_of_int !last);
          output_string oc " d";
          List.iter (fun h -> item (Conv.int_of_pos h)) ids;
          item 0;
          output_char oc '\n')
    p;
  close_out oc
