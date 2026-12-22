# aizelin-sat

**Français** · [English](README.en.md)

Projet 9 d'Aizelin : solveur SAT vérifié, en Rocq (bibliothèque standard seule). Indépendant de la pile RISC-V.

## État (jalon 1)
- `spec/Lrat.v` : vérificateur de certificats **LRAT, fragment RUP** (ajouts avec chaîne d'indices, suppressions) sur littéraux entiers (convention DIMACS) et base de clauses `PositiveMap`. Théorème principal `lrat_check_sound : lrat_check f p = true -> unsat f`, où `unsat f` signifie qu'aucune valuation ne satisfait toutes les clauses de `f`.
- `spec/Dimacs.v` : lecture du texte DIMACS et LRAT (commentaires `c`/`p` ignorés, indices négatifs = RAT refusés) et `check_strings_sound` : si `parse_dimacs d = Some f` et que le contrôle de bout en bout réussit, `unsat f`.
- `spec/TestLrat.v` (par `vm_compute`) : pigeons 3→2 (9 clauses), 4→3 (22), 5→4 (45), 3-SAT aléatoire à 12 variables et 70 clauses ; neuf cas refusés (certificat tronqué, indice manquant ou inconnu, clause apprise fausse, identifiant déjà pris, indice négatif, littéral 0, usage d'une clause supprimée).
- `Print Assumptions` : « Closed under the global context » pour `lrat_check_sound`, `check_strings_sound` et l'exemple instancié.

Limites : pas de RAT ; une clause « unitaire » avec doublon de littéral est refusée (conservateur) ; un indice doit désigner une clause unitaire ou falsifiée au moment de son traitement, le dernier falsifié.

## Solveurs
- `spec/Dpll.v` : DPLL produisant le certificat ; `solve_unsat_sound` (`Unsat p -> lrat_check f p = true`) et `solve_sat_sound` (`Sat v -> sat_cnf v f`).
- `spec/Analyze.v` : analyse de conflit à 1-UIP (résolution avec les raisons du niveau courant, indices LRAT = raisons de la plus ancienne à la plus récente puis clause conflit) ; `analyze_uip` (un seul littéral au niveau du conflit), `learn_implied` (une clause apprise acceptée par le vérificateur est une conséquence de la formule).
- `spec/Cdcl.v` : CDCL avec apprentissage, retour arrière non chronologique et carburant explicite ; `solve_cdcl_unsat_sound` et `solve_cdcl_sat_sound`. Chaque clause apprise passe par `add_ok` avant d'entrer dans la base : la correction ne dépend pas de la qualité de l'analyse. Le carburant épuisé (`CFuel`) est distinct d'un refus du vérificateur (`CFail`) ; `cdcl_no_fail` prouve que la boucle ne rend jamais `CFail` sous l'invariant `Inv` (`spec/Trace.v` : clauses sans zéro ni doublon, trace cohérente, niveaux ordonnés, analyse 1-UIP toujours acceptée par `add_ok`).
- `spec/Normalize.v` : avant la boucle, suppression des doublons de littéraux (`nodup`), pas `Add` RUP à un indice pour chaque clause modifiée ; une clause modifiée devenue tautologique est écartée (`[1;1;-1]`), une tautologie sans doublon est conservée (`[1;-1]`) ; `normalize_spec` (la base obtenue contient les clauses normalisées), `normalize_sat` et `nodup_sat` (équivalence sémantique). `solve_cdcl` rend `Unknown` si une clause contient le littéral 0 ; sinon `cdcl_start_no_fail` : le démarrage établit l'invariant initial et la boucle ne rend jamais `CFail`.
- `spec/Termination.v` : `solve_cdcl_complete` : sans littéral 0 et avec un carburant d'au moins `cdcl_bound f` = 2^(N+2) (N variables), `solve_cdcl` rend `Sat` ou `Unsat`. La mesure est le rang préfixe de la trace, lue comme un mot sur {décision, propagation}.
- Tests (`vm_compute`) : `TestSolve.v`, `TestCdcl.v` (dont carburant égal à `cdcl_bound`), `TestCdclRand.v` (3-SAT aléatoire, certificats acceptés).

Limites : la borne de carburant est exponentielle en le nombre de variables (entier unaire, praticable sous `vm_compute` pour une vingtaine de variables au plus), pas de suppression de clauses, propagation par balayage naïf.

## Instances
`tests/*.cnf` et `tests/*.lrat` sont engendrés par `python3 tools/gen_lrat.py` (DPLL à arbre de décisions, chaînes de propagation enregistrées) avec `spec/TestInstances.v`, qui les embarque en chaînes.

## Compilation
Dans WSL, switch opam avec Rocq 9.2 : `bash scripts/build.sh` (un fichier à la fois, journal dans `build/log.txt`).

## Suite
Propagation à deux littéraux surveillés, heuristique de décision, suppression de clauses ; extraction ou bedrock2.

## Licence
[Apache License 2.0](LICENSE).
