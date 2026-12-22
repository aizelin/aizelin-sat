(* aizelin-sat FILE.cnf [--proof OUT.lrat] [--stats] [--solver fast|core|ref]
   fast (défaut) : noyau vérifié [solve_fast] guidé par [Oracle] ; core : le même noyau avec un oracle muet ;
   ref : le CDCL de référence [solve_cdcl].
   Sortie DIMACS ([s ...], [v ... 0]), codes 10 (SAT), 20 (UNSAT), 0 (UNKNOWN), 1 (erreur).
   La lecture et la recherche sont le code extrait de Rocq ; ce fichier (affichage, écriture) n'est pas vérifié. *)
open Sat_core

type kind = Fast | Core | Ref

let usage () =
  prerr_endline "usage : aizelin-sat FILE.cnf [--proof OUT.lrat] [--stats] [--solver fast|core|ref]";
  exit 1

(* Nombre de variables : en-tête [p cnf N M] et plus grande variable des clauses. *)
let header_vars text =
  let n = ref 0 in
  List.iter
    (fun line ->
      match String.split_on_char ' ' (String.map (fun c -> if c = '\t' || c = '\r' then ' ' else c) line)
            |> List.filter (( <> ) "") with
      | "p" :: "cnf" :: v :: _ -> (match int_of_string_opt v with Some v -> n := v | None -> ())
      | _ -> ())
    (String.split_on_char '\n' text);
  !n

(* Le résultat et les compteurs de l'oracle. *)
let solve kind f =
  match kind with
  (* Carburant [max_int] : jamais épuisé en pratique. *)
  | Ref -> (solve_cdcl f max_int, [])
  | Core ->
      (solve_fast Adapter.silent () f Adapter.restarts (Adapter.fuel (Adapter.distinct_vars f)), [])
  | Fast ->
      let o = Oracle.create ~nvars:(Report.max_var f) in
      let r = solve_fast Adapter.search o f Adapter.restarts (Adapter.fuel (Adapter.distinct_vars f)) in
      (r, Oracle.stats o)

let run cnf_path proof_path kind stats =
  let text = Conv.read_file cnf_path in
  let f =
    match parse_dimacs (Conv.chars_of_string text) with
    | Some f -> f
    | None ->
        Printf.eprintf "aizelin-sat : DIMACS illisible : %s\n" cnf_path;
        exit 1
  in
  let result, counters = solve kind f in
  if stats then List.iter (fun (k, n) -> Printf.printf "c %s %d\n" k n) counters;
  match result with
  | Unsat p ->
      Option.iter (fun path -> Report.write_proof path p) proof_path;
      if stats then Printf.printf "c proof_steps %d\n" (List.length p);
      print_endline "s UNSATISFIABLE";
      exit 20
  | Sat v ->
      print_endline "s SATISFIABLE";
      Report.print_model v (max (header_vars text) (Report.max_var f));
      exit 10
  | Unknown ->
      print_endline "s UNKNOWN";
      exit 0

let () =
  Conv.grow_stack ();
  let file = ref None and proof = ref None and kind = ref Fast and stats = ref false in
  let rec args = function
    | [] -> ()
    | "--proof" :: out :: rest -> proof := Some out; args rest
    | "--stats" :: rest -> stats := true; args rest
    | "--solver" :: k :: rest ->
        kind := (match k with "fast" -> Fast | "core" -> Core | "ref" -> Ref | _ -> usage ());
        args rest
    | a :: rest when !file = None && a <> "" && a.[0] <> '-' -> file := Some a; args rest
    | _ -> usage ()
  in
  args (List.tl (Array.to_list Sys.argv));
  match !file with
  | None -> usage ()
  | Some file -> Conv.guard "aizelin-sat" (fun () -> run file !proof !kind !stats)
