(* Conversions entre types OCaml et types extraits, lecture des fichiers. Code non vérifié. *)
open Sat_core

(* [positive] et [z] de Rocq vers [int]. Les valeurs viennent de fichiers : hors de la plage d'un int, refus. *)
exception Too_big

let rec int_of_pos = function
  | XH -> 1
  | XO p -> double p
  | XI p -> double p + 1
(* [max_int] est impair : [2n] et [2n + 1] tiennent si et seulement si [n <= max_int / 2]. *)
and double p =
  let n = int_of_pos p in
  if n > max_int / 2 then raise Too_big else 2 * n

let int_of_z = function
  | Z0 -> 0
  | Zpos p -> int_of_pos p
  | Zneg p -> - (int_of_pos p)

let rec pos_of_int n =
  if n <= 1 then XH
  else if n land 1 = 0 then XO (pos_of_int (n lsr 1))
  else XI (pos_of_int (n lsr 1))

let z_of_int n =
  if n = 0 then Z0 else if n > 0 then Zpos (pos_of_int n) else Zneg (pos_of_int (- n))

(* Fichier entier, puis [char list] (le [string] de Rocq), construite sans récursion. *)
let read_file path = In_channel.with_open_bin path In_channel.input_all

let chars_of_string s =
  let rec go i acc = if i < 0 then acc else go (i - 1) (s.[i] :: acc) in
  go (String.length s - 1) []

(* Les analyseurs extraits ne sont pas récursifs terminaux et OCaml 4.14 s'exécute sur la pile du système (souvent
   8 Mio) : le programme se relance une fois, dans le même processus, avec la pile illimitée ou à la limite dure.
   Sans [/bin/sh], il continue avec la pile courante. *)
let grow_stack () =
  let var = "AIZELIN_STACK" in
  if Sys.getenv_opt var = None then begin
    Unix.putenv var "1";
    let script =
      "ulimit -s unlimited 2>/dev/null || ulimit -s \"$(ulimit -H -s)\" 2>/dev/null; exec \"$0\" \"$@\"" in
    let args = List.tl (Array.to_list Sys.argv) in
    try Unix.execv "/bin/sh" (Array.of_list ("sh" :: "-c" :: script :: Sys.executable_name :: args))
    with Unix.Unix_error _ -> ()
  end

let guard prog f =
  try f () with
  | Too_big ->
      Printf.eprintf "%s : entier trop grand (maximum %d)\n" prog max_int;
      exit 1
  | Stack_overflow ->
      Printf.eprintf "%s : pile insuffisante (relever la limite dure : ulimit -s)\n" prog;
      exit 1
  | Out_of_memory ->
      Printf.eprintf "%s : mémoire insuffisante\n" prog;
      exit 1
  (* [Invalid_argument] : [Array.make], pour un numéro de variable au-delà des tables d'OCaml. *)
  | Sys_error m | Invalid_argument m ->
      Printf.eprintf "%s : %s\n" prog m;
      exit 1
