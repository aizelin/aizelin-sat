# aizelin-sat

**Français** · [English](README.en.md)

Projet 9 d'Aizelin : solveur SAT vérifié, en Rocq (bibliothèque standard seule). Indépendant de la pile RISC-V.

## État (jalon 1)
- `spec/Lrat.v` : vérificateur de certificats **LRAT, fragment RUP** (ajouts avec chaîne d'indices, suppressions) sur littéraux entiers (convention DIMACS) et base de clauses `PositiveMap`. Théorème principal `lrat_check_sound : lrat_check f p = true -> unsat f`, où `unsat f` signifie qu'aucune valuation ne satisfait toutes les clauses de `f`.
- `spec/Dimacs.v` : lecture du texte DIMACS et LRAT (commentaires `c`/`p` ignorés, indices négatifs = RAT refusés) et `check_strings_sound` : si `parse_dimacs d = Some f` et que le contrôle de bout en bout réussit, `unsat f`.
- `spec/TestLrat.v` (par `vm_compute`) : pigeons 3→2 (9 clauses), 4→3 (22), 5→4 (45), 3-SAT aléatoire à 12 variables et 70 clauses ; neuf cas refusés (certificat tronqué, indice manquant ou inconnu, clause apprise fausse, identifiant déjà pris, indice négatif, littéral 0, usage d'une clause supprimée).
- `Print Assumptions` : « Closed under the global context » pour `lrat_check_sound`, `check_strings_sound` et l'exemple instancié.

Limites : pas de RAT ; une clause « unitaire » avec doublon de littéral est refusée (conservateur) ; un indice doit désigner une clause unitaire ou falsifiée au moment de son traitement, le dernier falsifié.

## Instances
`tests/*.cnf` et `tests/*.lrat` sont engendrés par `python3 tools/gen_lrat.py` (DPLL à arbre de décisions, chaînes de propagation enregistrées) avec `spec/TestInstances.v`, qui les embarque en chaînes.

## Compilation
Dans WSL, switch opam avec Rocq 9.2 : `bash scripts/build.sh` (un fichier à la fois, journal dans `build/log.txt`).

## Suite
Jalon 2 : solveur DPLL puis CDCL en Rocq produisant le certificat, avec preuve que la réponse `Unsat` est acceptée et que `Sat` fournit un modèle. Jalon 3 : extraction ou bedrock2.

## Licence
[Apache License 2.0](LICENSE).
