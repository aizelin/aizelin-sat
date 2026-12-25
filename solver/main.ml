(* aizelin-sat FILE.cnf [--proof OUT.lrat] [--stats] [--solver fast|core|ref] [--delete-clauses]
   fast (défaut) : noyau vérifié [solve_fast] guidé par [Oracle] ; core : le même noyau avec un oracle muet ;
   ref : le CDCL de référence [solve_cdcl].
   --delete-clauses : l'oracle de fast oublie des clauses apprises aux redémarrages (non par défaut ; sans effet
   avec core et ref).
   Sortie DIMACS ([s ...], [v ... 0]), codes 10 (SAT), 20 (UNSAT), 0 (UNKNOWN), 1 (erreur).
   La lecture et la recherche sont le code extrait de Rocq ; ce fichier (affichage, écriture) n'est pas vérifié. *)
open Sat_core

type kind = Fast | Core | Ref

(* Plus grand numéro de variable accepté, en-tête compris : les tables et le modèle affiché ont cette taille. *)
let max_nvars = 100_000_000

let usage () =
  prerr_endline "usage : aizelin-sat FILE.cnf [--proof OUT.lrat] [--stats] [--solver fast|core|ref] [--delete-clauses]";
  exit 1

(* Le résultat et les compteurs de l'oracle. *)
let solve kind deletion f =
  match kind with
  (* Carburant [max_int] : jamais épuisé en pratique. *)
  | Ref -> (solve_cdcl f max_int, [])
  | Core ->
      (solve_fast Adapter.silent () f Adapter.restarts (Adapter.fuel (Adapter.distinct_vars f)), [])
  | Fast ->
      let o = Oracle.create ~deletion ~nvars:(Report.max_var f) in
      let r = solve_fast Adapter.search o f Adapter.restarts (Adapter.fuel (Adapter.distinct_vars f)) in
      (r, Oracle.stats o)

let run cnf_path proof_path kind deletion stats =
  let text = Conv.chars_of_string (Conv.read_file cnf_path) in
  let f =
    match parse_dimacs text with
    | Some f -> f
    | None ->
        Printf.eprintf
          "aizelin-sat : DIMACS illisible : %s\n\
           attendu : une seule ligne « p cnf N M », puis exactement M clauses, chacune terminée par 0\n" cnf_path;
        exit 1
  in
  (* Nombre de variables : en-tête et plus grande variable des clauses. Calculé avant la recherche : un entier
     trop grand pour un int est refusé ici. *)
  let header = match dimacs_header text with Some (n, _) -> Conv.int_of_z n | None -> 0 in
  let nvars = max header (Report.max_var f) in
  if nvars > max_nvars then begin
    Printf.eprintf "aizelin-sat : numéro de variable trop grand : %d (maximum %d)\n" nvars max_nvars;
    exit 1
  end;
  let result, counters = solve kind deletion f in
  if stats then List.iter (fun (k, n) -> Printf.printf "c %s %d\n" k n) counters;
  match result with
  | Unsat p ->
      Option.iter (fun path -> Report.write_proof path p) proof_path;
      if stats then Printf.printf "c proof_steps %d\n" (List.length p);
      print_endline "s UNSATISFIABLE";
      exit 20
  | Sat v ->
      print_endline "s SATISFIABLE";
      Report.print_model v nvars;
      exit 10
  | Unknown ->
      print_endline "s UNKNOWN";
      exit 0

let () =
  Conv.grow_stack ();
  let file = ref None and proof = ref None and kind = ref Fast and stats = ref false in
  let deletion = ref false in
  let rec args = function
    | [] -> ()
    | "--proof" :: out :: rest -> proof := Some out; args rest
    | "--stats" :: rest -> stats := true; args rest
    | "--delete-clauses" :: rest -> deletion := true; args rest
    | "--solver" :: k :: rest ->
        kind := (match k with "fast" -> Fast | "core" -> Core | "ref" -> Ref | _ -> usage ());
        args rest
    | a :: rest when !file = None && a <> "" && a.[0] <> '-' -> file := Some a; args rest
    | _ -> usage ()
  in
  args (List.tl (Array.to_list Sys.argv));
  match !file with
  | None -> usage ()
  | Some file -> Conv.guard "aizelin-sat" (fun () -> run file !proof !kind !deletion !stats)
