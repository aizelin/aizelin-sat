(** Tests par [vm_compute] du solveur CDCL : certificats acceptés, modèles vérifiés, apprentissage effectif. *)
From Stdlib Require Import ZArith List String.
From AizelinSAT Require Import Lrat Dimacs Dpll Cdcl Termination TestInstances.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition fuel_t : nat := (200 * 100)%nat.

Definition unsat_ok (s : string) : bool :=
  match parse_dimacs s with
  | Some f => match solve_cdcl f fuel_t with Unsat p => lrat_check f p | _ => false end
  | None => false
  end.

(** Nombre de clauses apprises (pas [Add] moins la clause vide) ; 0 si le solveur ne rend pas [Unsat]. *)
Definition nb_learned (s : string) : nat :=
  match parse_dimacs s with
  | Some f => match solve_cdcl f fuel_t with Unsat p => List.length p | _ => 0%nat end
  | None => 0%nat
  end.

Definition sat_ok (s : string) : bool :=
  match parse_dimacs s with
  | Some f => match solve_cdcl f fuel_t with Sat v => forallb (existsb (eval_lit v)) f | _ => false end
  | None => false
  end.

Example php32_cdcl : unsat_ok php32_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example php43_cdcl : unsat_ok php43_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example php54_cdcl : unsat_ok php54_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example rand12_cdcl : unsat_ok rand12_cnf = true.
Proof. vm_compute. reflexivity. Qed.

(** Des clauses ont bien été apprises (preuve plus longue qu'un simple conflit). *)
Compute nb_learned php32_cnf.
Compute nb_learned php43_cnf.
Compute nb_learned php54_cnf.
Compute nb_learned rand12_cnf.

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

Example sat1_cdcl : sat_ok sat1 = true.
Proof. vm_compute. reflexivity. Qed.
Example sat2_cdcl : sat_ok sat2 = true.
Proof. vm_compute. reflexivity. Qed.
Example vide_cdcl : sat_ok "p cnf 0 0
"%string = true.
Proof. vm_compute. reflexivity. Qed.
Example clause_vide_cdcl : unsat_ok "p cnf 1 1
0
"%string = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions solve_cdcl_unsat_sound.
Print Assumptions solve_cdcl_sat_sound.

(** Avec le carburant [cdcl_bound] (voir [Termination]), la réponse est [Sat] ou [Unsat], et elle est correcte.
    Les bornes sont 2^(N+2) : 32 ([sat1]), 128 ([sat2]), 256 ([php32]), 16384 ([php43], [rand12]). *)
Definition bound_ok (s : string) : bool :=
  match parse_dimacs s with
  | Some f =>
      match solve_cdcl f (cdcl_bound f) with
      | Unsat p => lrat_check f p
      | Sat v => forallb (existsb (eval_lit v)) f
      | Unknown => false
      end
  | None => false
  end.

Example sat1_bound : bound_ok sat1 = true.
Proof. vm_compute. reflexivity. Qed.
Example sat2_bound : bound_ok sat2 = true.
Proof. vm_compute. reflexivity. Qed.
Example php32_bound : bound_ok php32_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example php43_bound : bound_ok php43_cnf = true.
Proof. vm_compute. reflexivity. Qed.
Example rand12_bound : bound_ok rand12_cnf = true.
Proof. vm_compute. reflexivity. Qed.
