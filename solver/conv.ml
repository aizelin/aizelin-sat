(* Conversions entre types OCaml et types extraits, lecture des fichiers. Code non vérifié. *)
open Sat_core

(* [positive] et [z] de Rocq vers [int] (les valeurs viennent de fichiers : elles tiennent dans un int). *)
let rec int_of_pos = function
  | XH -> 1
  | XO p -> 2 * int_of_pos p
  | XI p -> 2 * int_of_pos p + 1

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

(* Les analyseurs extraits ne sont pas récursifs terminaux : sans grande pile, les gros fichiers débordent. *)
let guard prog f =
  try f () with
  | Stack_overflow ->
      Printf.eprintf "%s : pile insuffisante, lancer `ulimit -s unlimited` avant\n" prog;
      exit 1
  | Out_of_memory ->
      Printf.eprintf "%s : mémoire insuffisante\n" prog;
      exit 1
  | Sys_error m ->
      Printf.eprintf "%s : %s\n" prog m;
      exit 1
