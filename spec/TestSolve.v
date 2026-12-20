(** Tests par [vm_compute] du solveur DPLL : certificats acceptés, modèles vérifiés ; hypothèses des théorèmes. *)
From Stdlib Require Import ZArith List String.
From AizelinSAT Require Import Lrat Dimacs Dpll TestInstances.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition unsat_ok (s : string) : bool :=
  match parse_dimacs s with
  | Some f => match solve f with Unsat p => lrat_check f p | _ => false end
  | None => false
  end.

Definition sat_ok (s : string) : bool :=
  match parse_dimacs s with
  | Some f => match solve f with Sat v => forallb (existsb (eval_lit v)) f | _ => false end
  | None => false
  end.

(** * Instances insatisfiables : le certificat produit est accepté *)

Example php32_solve : unsat_ok php32_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example php43_solve : unsat_ok php43_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example php54_solve : unsat_ok php54_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example rand12_solve : unsat_ok rand12_cnf = true.
Proof. vm_compute. reflexivity. Qed.

(** * Instances satisfiables : le modèle rendu satisfait chaque clause *)

Definition sat1 := "p cnf 3 3
1 2 0
-1 3 0
-2 -3 0
"%string.

Definition sat2 := "p cnf 5 7
1 2 3 0
-1 -2 0
-2 -3 0
-1 -3 0
4 5 0
-4 -5 0
-1 4 0
"%string.

Definition sat3 := "p cnf 1 1
1 0
"%string.

Example sat1_solve : sat_ok sat1 = true.
Proof. vm_compute. reflexivity. Qed.
Example sat2_solve : sat_ok sat2 = true.
Proof. vm_compute. reflexivity. Qed.
Example sat3_solve : sat_ok sat3 = true.
Proof. vm_compute. reflexivity. Qed.

(** Formule vide : satisfiable ; clause vide : insatisfiable. *)
Example vide_sat : sat_ok "p cnf 0 0
"%string = true.
Proof. vm_compute. reflexivity. Qed.
Example clause_vide : unsat_ok "p cnf 1 1
0
"%string = true.
Proof. vm_compute. reflexivity. Qed.

(** * Hypothèses *)
Print Assumptions solve_unsat_sound.
Print Assumptions solve_sat_sound.
