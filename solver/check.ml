(* aizelin-check FILE.cnf FILE.lrat : analyseurs et vérificateur [lrat_check_fast] extraits de Rocq
   ([lrat_check_fast_eq] : même réponse que [lrat_check], spec/Fast.v).
   Code 0 si et seulement si le certificat est accepté (alors la formule lue est insatisfiable :
   [check_strings_sound] dans spec/Dimacs.v) ; 1 s'il est refusé ; 2 si un fichier est illisible. *)
open Sat_core

let fail path =
  Printf.eprintf "aizelin-check : fichier illisible : %s\n" path;
  exit 2

let run cnf_path lrat_path =
  let read path = Conv.chars_of_string (Conv.read_file path) in
  let f = match parse_dimacs (read cnf_path) with Some f -> f | None -> fail cnf_path in
  let p = match parse_lrat (read lrat_path) with Some p -> p | None -> fail lrat_path in
  if lrat_check_fast f p then (print_endline "s VERIFIED"; exit 0)
  else (print_endline "s NOT VERIFIED"; exit 1)

let () =
  Conv.grow_stack ();
  match Sys.argv with
  | [| _; cnf; lrat |] -> Conv.guard "aizelin-check" (fun () -> run cnf lrat)
  | _ ->
      prerr_endline "usage : aizelin-check FILE.cnf FILE.lrat";
      exit 2
