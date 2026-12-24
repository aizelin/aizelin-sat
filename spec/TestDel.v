(** Tests par [vm_compute] de la suppression de clauses dans [solve_fast], avec un oracle à réponses écrites
    d'avance : suppression acceptée (notée [Del] dans le certificat), suppressions refusées (clause d'entrée, clause
    raison), certificat refusé quand une clause supprimée sert ensuite. *)
From Stdlib Require Import ZArith List PArith.
From AizelinSAT Require Import Lrat Dpll Trace Fast.
Import ListNotations.
Open Scope Z_scope.

Definition script : oracle (list answer) :=
  Oracle (list answer)
    (fun o => match o with a :: r => (a, r) | [] => (AStop, []) end)
    (fun _ o => o).

Definition run_script (f : cnf) (s : list answer) : Dpll.result := solve_fast (list answer) script s f 3%nat 1000%positive.

Definition dels (p : list step) : list positive :=
  flat_map (fun s => match s with Del ids => ids | _ => [] end) p.

Definition unsat_dels (f : cnf) (s : list answer) : option (bool * list positive) :=
  match run_script f s with Unsat p => Some (lrat_check f p, dels p) | _ => None end.

(** Les huit clauses sur trois variables. *)
Definition all3 : cnf :=
  [[1;2;3]; [1;2;-3]; [1;-2;3]; [1;-2;-3]; [-1;2;3]; [-1;2;-3]; [-1;-2;3]; [-1;-2;-3]].

(** Apprend la clause 9 = [-2 -1], puis redémarre en oubliant [ids]. *)
Definition learn9 (ids : list positive) : list answer :=
  [ADecide 1; ADecide 2; AUnit 7%positive 3; AConflict 8%positive [-2; -1] [7; 8]%positive 1%nat; ARestart ids].

(** Témoin : la clause apprise est oubliée et le certificat, avec son [Del], est accepté. *)
Example del_accepted : unsat_dels all3 (learn9 [9%positive]) = Some (true, [9%positive]).
Proof. vm_compute. reflexivity. Qed.

(** Clause d'entrée : refusée, aucun [Del]. *)
Example del_input_refused : unsat_dels all3 (learn9 [8%positive]) = Some (true, []).
Proof. vm_compute. reflexivity. Qed.

(** Clause raison d'une affectation du niveau 0 (la clause unitaire apprise 5) : refusée. *)
Definition all2 : cnf := [[1;2]; [-1;2]; [1;-2]; [-1;-2]].

Example del_reason_refused :
  unsat_dels all2 [ADecide 1; AUnit 2%positive 2; AConflict 4%positive [-1] [2; 4]%positive 0%nat;
                   ARestart [5%positive]] = Some (true, []).
Proof. vm_compute. reflexivity. Qed.

(** Une suppression d'une clause utilisée ensuite est refusée par le vérificateur. *)
Example del_then_use_rejected :
  lrat_check all2 [Add 5%positive [-1] [2; 4]%positive; Del [5%positive];
                   Add 6%positive [] [5; 1; 3]%positive] = false
  /\ lrat_check all2 [Add 5%positive [-1] [2; 4]%positive; Add 6%positive [] [5; 1; 3]%positive] = true.
Proof. vm_compute. split; reflexivity. Qed.

Print Assumptions solve_fast_unsat_sound.
Print Assumptions solve_fast_sat_sound.
Print Assumptions solve_fast_complete.
