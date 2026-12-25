(* aizelin-liar MODE SEED FILE.cnf PROOF.lrat : le noyau [solve_fast] face à un oracle menteur.
   Outil de test seulement (tools/test_solver.py).
   learnt : toute clause apprise proposée est faussée.
   mix    : un tiers des réponses, de toute nature, est faussé.
   empty  : deux réponses sur trois annoncent la clause vide.
   delete : une réponse sur trois est un redémarrage qui demande d'oublier des identifiants quelconques
            (clauses d'entrée, apprises, raisons, absentes).
   Sortie : [c lies], [c rejects], puis [s ...] et [v ...] ; mêmes codes que aizelin-sat. *)
open Sat_core

let usage () =
  prerr_endline "usage : aizelin-liar learnt|mix|empty|delete SEED FILE.cnf PROOF.lrat";
  exit 1

type mode = Learnt | Mix | Empty | Delete

let lies = ref 0
let rejects = ref 0

let liar mode seed f : Oracle.t oracle =
  let rng = Random.State.make [| seed |] in
  let int k = Random.State.int rng k in
  let nv = Report.max_var f and nc = List.length f in
  let lit () = if nv = 0 then 1 else (1 + int nv) * (if Random.State.bool rng then 1 else -1) in
  let id () = 1 + int (nc + 10) in
  (* tous les identifiants de la formule : la chaîne d'indices la plus généreuse *)
  let all () = List.init nc (fun i -> i + 1) in
  let bad_clause c =
    match int 6 with
    | 0 -> (match c with [] -> [ lit () ] | _ :: r -> r)
    | 1 -> (match List.rev c with [] -> [ lit () ] | _ :: r -> List.rev r)
    | 2 -> (match c with [] -> [ lit () ] | l :: r -> - l :: r)
    | 3 -> []
    | 4 -> [ lit () ]
    | _ -> [ lit (); lit () ]
  in
  let bad_hints hs =
    match int 4 with
    | 0 -> []
    | 1 -> (match hs with [] -> [ id () ] | _ :: r -> r)
    | 2 -> List.rev hs
    | _ -> all ()
  in
  let bad_conflict i c hs bj =
    match int 5 with
    | 0 -> Oracle.Conflict (i, bad_clause c, hs, bj)
    | 1 -> Oracle.Conflict (i, bad_clause c, all (), bj)
    (* la clause unitaire non démontrée : assertive au niveau 0, seul le contrôle RUP l'arrête *)
    | 2 -> Oracle.Conflict (i, (match c with [] -> [ lit () ] | l :: _ -> [ l ]), bad_hints hs, 0)
    | 3 -> Oracle.Conflict (i, bad_clause c, bad_hints hs, max 0 (bj + int 3 - 1))
    | _ -> Oracle.Conflict (i, [ lit () ], all (), 0)
  in
  let corrupt a =
    match mode, a with
    | Learnt, Oracle.Conflict (i, c, hs, bj) -> incr lies; bad_conflict i c hs bj
    | Learnt, a -> a
    | Mix, a when int 3 <> 0 -> a
    | Mix, a ->
        incr lies;
        (match int 4, a with
         | 0, _ -> Oracle.Restart []
         | 1, _ -> Oracle.Conflict (id (), [ lit () ], [ id (); id () ], int 3)
         | 2, _ -> Oracle.Stop
         | _, Oracle.Unit (i, l) ->
             (match int 3 with
              | 0 -> Oracle.Unit (i, - l)
              | 1 -> Oracle.Unit (id (), l)
              | _ -> Oracle.Unit (i, lit ()))
         | _, Oracle.Decide l ->
             (match int 3 with
              | 0 -> Oracle.Decide 0
              | 1 -> Oracle.Decide (nv + 7)
              | _ -> Oracle.Decide (- l))
         | _, Oracle.Conflict (i, c, hs, bj) -> bad_conflict i c hs bj
         | _, (Oracle.Restart _ | Oracle.Stop) -> Oracle.Unit (id (), lit ()))
    | Delete, a when int 3 <> 0 -> a
    | Delete, _ ->
        incr lies;
        (* le plus souvent peu d'identifiants, au-delà de la formule : des apprises, donc parfois acceptés *)
        let any () = if int 4 = 0 then id () else nc + 1 + int 40 in
        Oracle.Restart (List.init (1 + int 3) (fun _ -> any ()))
    | Empty, a ->
        (match int 3 with
         | 0 -> a
         | 1 -> incr lies; Oracle.Conflict (id (), [], all (), 0)
         | _ -> incr lies; Oracle.Conflict (id (), [], [], 0))
  in
  { o_next = (fun s -> (Adapter.answer_of (corrupt (Oracle.next s)), s));
    o_event =
      (fun e s ->
        (match e with EReject -> incr rejects | _ -> ());
        Oracle.event s (Adapter.event_of e);
        s) }

let run mode seed cnf_path proof_path =
  let f =
    match parse_dimacs (Conv.chars_of_string (Conv.read_file cnf_path)) with
    | Some f -> f
    | None -> prerr_endline "aizelin-liar : DIMACS illisible"; exit 1
  in
  let o = Oracle.create ~deletion:false ~nvars:(Report.max_var f) in
  let result =
    solve_fast (liar mode seed f) o f Adapter.restarts (Adapter.fuel (Adapter.distinct_vars f))
  in
  Printf.printf "c lies %d\nc rejects %d\n" !lies !rejects;
  match result with
  | Unsat p ->
      Report.write_proof proof_path p;
      print_endline "s UNSATISFIABLE";
      exit 20
  | Sat v ->
      print_endline "s SATISFIABLE";
      Report.print_model v (Report.max_var f);
      exit 10
  | Unknown ->
      print_endline "s UNKNOWN";
      exit 0

let () =
  match Sys.argv with
  | [| _; mode; seed; cnf; proof |] ->
      let mode = match mode with "learnt" -> Learnt | "mix" -> Mix | "empty" -> Empty | "delete" -> Delete | _ -> usage () in
      let seed = match int_of_string_opt seed with Some s -> s | None -> usage () in
      Conv.guard "aizelin-liar" (fun () -> run mode seed cnf proof)
  | _ -> usage ()
