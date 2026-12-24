(* Raccord entre le noyau extrait ([solve_fast]) et les oracles. Code non vérifié : une erreur ici ne peut
   produire qu'un refus du noyau ou une recherche plus lente, jamais une réponse fausse. *)
open Sat_core

let event_of = function
  | EAssign (l, lvl, r) -> Oracle.Assign (Conv.int_of_z l, lvl, Option.map Conv.int_of_pos r)
  | EBackjump lvl -> Oracle.Backjump lvl
  | ELearn (id, c) -> Oracle.Learn (Conv.int_of_pos id, List.map Conv.int_of_z c)
  | EReject -> Oracle.Reject

(* [rev_map] puis [rev] : les chaînes d'indices peuvent être longues. *)
let map f l = List.rev (List.rev_map f l)

let answer_of = function
  | Oracle.Unit (i, l) -> AUnit (Conv.pos_of_int i, Conv.z_of_int l)
  | Oracle.Decide l -> ADecide (Conv.z_of_int l)
  | Oracle.Conflict (i, c, hs, bj) ->
      AConflict (Conv.pos_of_int i, map Conv.z_of_int c, map Conv.pos_of_int hs, bj)
  | Oracle.Restart ids -> ARestart (map Conv.pos_of_int ids)
  | Oracle.Stop -> AStop

(* Moteur à deux littéraux surveillés (option [--solver fast]) : l'état est modifié en place. *)
let search : Oracle.t oracle =
  { o_next = (fun s -> (answer_of (Oracle.next s), s));
    o_event = (fun e s -> Oracle.event s (event_of e); s) }

(* Oracle muet (option [--solver core]) : chaque pas est le pas de repli vérifié. *)
let silent : unit oracle = { o_next = (fun () -> (AStop, ())); o_event = (fun _ () -> ()) }

let distinct_vars f =
  let h = Hashtbl.create 1024 in
  List.iter (List.iter (fun l -> Hashtbl.replace h (abs (Conv.int_of_z l)) ())) f;
  Hashtbl.length h

(* Budget de redémarrages R = 2^30 et carburant 2^(N+33), N = nombre de variables distinctes.
   [solve_fast_complete] demande (R+1) * 2^(N+2) <= carburant ; or R+1 <= 2^31. *)
let restarts = 1 lsl 30

let fuel nvars =
  let rec double k p = if k = 0 then p else double (k - 1) (XO p) in
  double (nvars + 33) XH
