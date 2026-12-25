(** Tests par [vm_compute] : certificats acceptés (pigeons, instance aléatoire), certificats refusés. *)
From Stdlib Require Import ZArith List Ascii String.
From AizelinSAT Require Import Lrat Dimacs TestInstances.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Local Abbreviation ok d l := (check_strings d l = true).
Local Abbreviation ko d l := (check_strings d l = false).

(** * Certificats acceptés *)

Example php32_ok : ok php32_cnf php32_lrat.
Proof. vm_compute. reflexivity. Qed.
Example php43_ok : ok php43_cnf php43_lrat.
Proof. vm_compute. reflexivity. Qed.
Example php54_ok : ok php54_cnf php54_lrat.
Proof. vm_compute. reflexivity. Qed.
Example rand12_ok : ok rand12_cnf rand12_lrat.
Proof. vm_compute. reflexivity. Qed.

(** Lecture : 5→4 = 20 variables, 45 clauses ; 3-SAT aléatoire = 70 clauses. *)
Example php54_size : option_map (@List.length clause) (parse_dimacs php54_cnf) = Some 45%nat.
Proof. vm_compute. reflexivity. Qed.
Example rand12_size : option_map (@List.length clause) (parse_dimacs rand12_cnf) = Some 70%nat.
Proof. vm_compute. reflexivity. Qed.
Example lex_small : lex "c commentaire
p cnf 2 2
1 -2 0
d 12" = Some [TInt 1; TInt (-2); TInt 0; TD; TInt 12].
Proof. vm_compute. reflexivity. Qed.

(** * Certificats refusés *)

(** Certificat de pigeons 3→2 sans son dernier pas (la clause vide n'est pas dérivée). *)
Example php32_tronque : ko php32_cnf "10 -1 0 4 5 2 3 7 9 0
11 1 0 1 7 8 2 3 6 0
".
Proof. vm_compute. reflexivity. Qed.

(** Indice d'unité supprimé de la chaîne du premier pas. *)
Example php32_indice_manquant : ko php32_cnf "10 -1 0 4 5 2 3 7 0
11 1 0 1 7 8 2 3 6 0
12 0 10 11 0
".
Proof. vm_compute. reflexivity. Qed.

(** Indice vers une clause inexistante. *)
Example php32_indice_inconnu : ko php32_cnf "10 -1 0 4 5 2 3 7 9 99 0
12 0 10 0
".
Proof. vm_compute. reflexivity. Qed.

(** Clause vide non justifiée sur une formule satisfiable (1 ∨ 2) ∧ (¬1 ∨ 2). *)
Example sat_vide_injustifie : ko "p cnf 2 2
1 2 0
-1 2 0
" "3 0 1 2 0
".
Proof. vm_compute. reflexivity. Qed.

(** Clause « apprise » non impliquée : la chaîne rencontre une clause satisfaite. *)
Example sat_ajout_faux : ko "p cnf 2 1
1 2 0
" "2 -1 0 1 0
3 0 2 1 0
".
Proof. vm_compute. reflexivity. Qed.

(** Identifiant déjà pris. *)
Example id_deja_pris : ko php32_cnf "9 -1 0 4 5 2 3 7 9 0
".
Proof. vm_compute. reflexivity. Qed.

(** Indice négatif (RAT) : refusé à la lecture ; littéral 0 refusé par le vérificateur. *)
Example rat_refuse : parse_lrat "10 1 0 -3 4 0
" = None.
Proof. vm_compute. reflexivity. Qed.
Example lit_zero_refuse :
  lrat_check [[1; 2]; [-1; 2]; [-2]] [Add 4%positive [0] [1%positive]; Add 5%positive [] [4%positive]] = false.
Proof. vm_compute. reflexivity. Qed.

(** Formule + clause vide dans la formule : une unité contradictoire se réfute en un pas. *)
Example unites_ok : ok "p cnf 1 2
1 0
-1 0
" "3 0 1 2 0
".
Proof. vm_compute. reflexivity. Qed.

(** Suppression d'une clause puis usage de son indice : refusé. *)
Example suppression_puis_usage : ko "p cnf 1 2
1 0
-1 0
" "2 d 1 0
3 0 1 2 0
".
Proof. vm_compute. reflexivity. Qed.

(** Théorème de bout en bout instancié : la CNF de pigeons 3→2 lue du texte est insatisfiable. *)
Example php32_unsat : forall f, parse_dimacs php32_cnf = Some f -> unsat f.
Proof. intros f H. exact (check_strings_sound _ _ f H php32_ok). Qed.

(** Fin SATLIB : « % » puis « 0 » ignorés en fin de CNF, et seulement là. *)
Example satlib_trailer : parse_dimacs "p cnf 2 1
1 -2 0
%
0

" = Some ((1 :: -2 :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.

Example satlib_percent_milieu : parse_dimacs "p cnf 2 2
1 -2 0
%
2 0
" = None.
Proof. vm_compute. reflexivity. Qed.

Example satlib_pas_en_lrat : parse_lrat "%
0
" = None.
Proof. vm_compute. reflexivity. Qed.

(** Fins de ligne : CR seul et CRLF, comme LF. *)
Local Abbreviation cr := (String "013"%char EmptyString).
Local Abbreviation crlf := (String "013"%char (String "010"%char EmptyString)).
Local Abbreviation text sep ls := (String.concat sep (ls ++ (""%string :: nil))%list).
Local Abbreviation deux_unites := ("p cnf 1 2" :: "1 0" :: "-1 0" :: nil)%string.

Example cr_seul : parse_dimacs (text cr deux_unites) = Some ((1 :: nil) :: (-1 :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.
Example crlf_satlib : parse_dimacs (text crlf (deux_unites ++ ("%" :: "0" :: nil)%string)) = Some ((1 :: nil) :: (-1 :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.
Example cr_lrat : ok (text cr deux_unites) (text cr ("3 0 1 2 0" :: nil)%string).
Proof. vm_compute. reflexivity. Qed.

(** En-tête « p cnf N M » : un seul, avant les clauses, M égal au nombre de clauses. *)
Example fichier_vide : parse_dimacs "" = None.
Proof. vm_compute. reflexivity. Qed.
Example sans_entete : parse_dimacs "1 0
-1 0
" = None.
Proof. vm_compute. reflexivity. Qed.
Example tronque : parse_dimacs "p cnf 1 2
1 0
" = None.
Proof. vm_compute. reflexivity. Qed.
Example trop_de_clauses : parse_dimacs "p cnf 1 1
1 0
-1 0
" = None.
Proof. vm_compute. reflexivity. Qed.
(** Le 0 final est exigé pour chaque clause, même la dernière ; une clause peut tenir sur plusieurs lignes. *)
Example clause_non_terminee : parse_dimacs "p cnf 1 2
1 0
-1
" = None.
Proof. vm_compute. reflexivity. Qed.
Example clause_non_terminee_satlib : parse_dimacs "p cnf 1 2
1 0
-1
%
0
" = None.
Proof. vm_compute. reflexivity. Qed.
Example clause_sur_deux_lignes : parse_dimacs "p cnf 2 1
1
-2 0
" = Some ((1 :: -2 :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.
(** Une variable au-delà de N est acceptée. *)
Example variable_au_dela_de_n : parse_dimacs "p cnf 1 1
1 5 0
" = Some ((1 :: 5 :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.
Example deux_entetes : parse_dimacs "p cnf 1 2
1 0
p cnf 1 2
-1 0
" = None.
Proof. vm_compute. reflexivity. Qed.
Example entete_apres_clause : parse_dimacs "1 0
p cnf 1 2
-1 0
" = None.
Proof. vm_compute. reflexivity. Qed.
Example entete_mal_forme : parse_dimacs "p cnf -1 0
" = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions php32_unsat.
Print Assumptions lrat_check_sound.
Print Assumptions check_strings_sound.
Print Assumptions parse_dimacs_count.
