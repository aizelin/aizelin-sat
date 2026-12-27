<div align="center">

# aizelin-sat

**Français** · [English](README.md)

**Un solveur SAT dont chaque réponse SAT ou UNSAT est prouvée juste en Rocq.**<br/>
La recherche est rapide et non vérifiée ; un noyau prouvé contrôle tout ce qu'elle propose.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![certificats: LRAT (RUP)](https://img.shields.io/badge/certificats-LRAT%20%28RUP%29-283272)

[En bref](#en-bref) · [Principe](#principe) · [Exemple](#exemple) · [Théorèmes](#ce-qui-est-prouvé) · [Confiance](#ce-qui-est-de-confiance) · [Compilation](#compiler-et-tester) · [Mesures](#mesures) · [Limites](#limites)

</div>

---

## En bref

| | |
|---|---|
| **Ce que c'est** | `aizelin-sat`, un solveur SAT (CDCL), et `aizelin-check`, un vérificateur de certificats LRAT, extraits de Rocq en OCaml |
| **Ce qui est prouvé** | Une réponse SAT donne un modèle de la formule lue ; une réponse UNSAT vient avec un certificat accepté, donc la formule n'a aucune solution |
| **Axiomes** | Aucun : `Print Assumptions` répond « Closed under the global context » pour les théorèmes ci-dessous |
| **Ce qui est de confiance** | Rocq et son extraction, OCaml, la lecture des fichiers et l'affichage |
| **Pour quoi** | De petites instances : ce n'est pas un concurrent des solveurs industriels |

## Principe

<p align="center">
  <img alt="Fonctionnement d'aizelin-sat : un oracle OCaml non vérifié propose, un noyau prouvé en Rocq contrôle chaque proposition et rend SAT avec un modèle ou UNSAT avec un certificat qu'aizelin-check peut rejouer" src="docs/img/how-it-works.fr.svg" width="640">
</p>

L'oracle choisit les décisions et les clauses à apprendre. Le noyau recontrôle chaque proposition : un oracle faux peut empêcher une réponse, pas la fausser.

## Exemple

Quatre pigeons dans trois trous, sans solution :

```console
$ aizelin-sat tests/php43.cnf --proof p.lrat
s UNSATISFIABLE
$ aizelin-check tests/php43.cnf p.lrat
s VERIFIED
```

Si l'on retire la dernière ligne du certificat, `aizelin-check` répond `s NOT VERIFIED` et sort avec le code 1.

## Ce qui est prouvé

`aizelin-sat` exécute `solve_fast` (`spec/Fast.v`), extrait en OCaml. La recherche est menée par un oracle OCaml non vérifié ; le noyau contrôle chacune de ses propositions. Pour **tout** oracle :

| Théorème | Énoncé |
|---|---|
| `solve_fast_unsat_sound` | une réponse `Unsat p` implique `lrat_check f p = true` |
| `solve_fast_sat_sound` | une réponse `Sat v` implique `sat_cnf v f` |
| `solve_fast_complete` | sans littéral 0 et avec un carburant d'au moins (R+1)·`cdcl_bound f`, la réponse n'est jamais `Unknown` |

`R` est le budget de redémarrages et `cdcl_bound f` = 2^(N+2), N étant le nombre de variables.

| Autres théorèmes | Énoncé |
|---|---|
| `lrat_check_sound` | `lrat_check f p = true -> unsat f` : aucune valuation ne satisfait `f` |
| `lrat_check_fast_eq` | le vérificateur exécuté par `aizelin-check` répond comme `lrat_check` |
| `check_strings_sound` | si le contrôle des deux textes réussit, la formule lue par `parse_dimacs` est insatisfiable (rien sur le format) |
| `parse_dimacs_count` | une formule lue dans un texte a exactement les M clauses annoncées par `p cnf N M` |
| `solve_cdcl_unsat_sound`, `solve_cdcl_sat_sound`, `solve_cdcl_complete` | le CDCL de référence (`--solver ref`) |
| `solve_unsat_sound`, `solve_sat_sound` | un DPLL (`spec/Dpll.v`), hors des binaires |

`Print Assumptions` rend « Closed under the global context » pour ces théorèmes : aucun axiome.

## Ce qui est de confiance

- Le noyau de Rocq, l'extraction (`ExtrOcamlNatInt` : `nat` devient `int` ; `ExtrOcamlString`), le compilateur et le runtime OCaml.
- Le code OCaml hors oracle (`solver/main.ml`, `report.ml`, `conv.ml`, `check.ml`) : lecture des fichiers, affichage de la réponse et du modèle, écriture du certificat.
- `parse_dimacs`, extrait de Rocq, définit la formule lue. Les théorèmes portent sur elle ; aucune spécification du format DIMACS n'est prouvée. CR et LF terminent une ligne ; les lignes `c` sont des commentaires. Le fichier est refusé s'il n'a pas exactement une ligne `p cnf N M` (N, M entiers naturels), avant toute clause, et exactement M clauses, chacune terminée par `0` ; une variable au-delà de N est acceptée. La fin des instances SATLIB est ignorée : une ligne `%` suivie seulement de lignes vides ou `0` ; tout autre contenu après `%` fait refuser le fichier. LRAT n'exige pas d'en-tête, et ses lignes `p` sont ignorées. `aizelin-sat` refuse un numéro de variable, ou un N, au-delà de 100 000 000.

Un certificat UNSAT se revérifie à part avec `aizelin-check`.

**L'oracle** (`solver/oracle.ml`, `solver/adapter.ml`) ne peut pas fausser une réponse : les clauses apprises passent par le vérificateur RUP, les propagations, décisions et retours sont recontrôlés, un modèle est évalué sur la formule. Il peut en revanche ralentir (une proposition refusée coûte un pas de repli, par balayage des clauses ; au plus 2^30 redémarrages à vide), épuiser la mémoire, boucler ou lever une exception : on n'a alors pas de réponse. Les théorèmes portent sur des oracles purs ; l'oracle OCaml modifie son état en place, mais le noyau ne fait que lui repasser cet état et ne lit que ses réponses.

## Compiler et tester

Linux ou WSL, switch opam avec Rocq 9.2 et `ocamlfind`, Python 3. `ROCQ_BIN` indique le répertoire de `rocq` (défaut : `~/.opam/riscv-verified/bin`).

```sh
bash scripts/build.sh          # preuves, journal dans build/log.txt
bash scripts/solver-build.sh   # extraction et binaires dans build/bin/
bash scripts/test-solver.sh    # tests ; options : --solver fast|core|ref, --small
bash scripts/bench.sh          # mesures dans build/bench/
```

```
aizelin-sat FILE.cnf [--proof OUT.lrat] [--stats] [--solver fast|core|ref] [--delete-clauses]
aizelin-check FILE.cnf FILE.lrat
```

Codes de `aizelin-sat` : 10 SAT, 20 UNSAT, 0 UNKNOWN, 1 erreur. Les analyseurs étant récursifs, les binaires relèvent eux-mêmes leur limite de pile au lancement (illimitée, sinon la limite dure ; par `/bin/sh`).

- `fast` (défaut) : oracle à deux littéraux surveillés, VSIDS, 1-UIP, redémarrages de Luby. Aucune clause n'est supprimée sans l'option `--delete-clauses` (sans effet avec `core` et `ref`) : avec elle, aux redémarrages, l'oracle demande d'oublier la moitié des clauses apprises de plus grand LBD (les clauses binaires, de LBD <= 2 et les raisons sont gardées). Le noyau refuse une liste qui nomme une clause d'entrée ou la raison d'une affectation en cours ; tout autre numéro est accepté et noté dans le certificat, même s'il ne désigne aucune clause (sans effet pour le vérificateur).
- `core` : le noyau sans oracle, chaque pas balaie les clauses.
- `ref` : `solve_cdcl`, le CDCL entièrement écrit en Rocq. Il ne répond pas en 1800 s sur la formule satisfiable à 20 000 variables des tests, qui lui est donc épargnée.

Les tests comparent les réponses à une force brute, font revérifier chaque certificat UNSAT par `aizelin-check` et évaluent chaque modèle. `aizelin-liar` (test seulement) oppose au noyau des oracles menteurs : clauses apprises toutes faussées, réponses de toute nature faussées, deux réponses sur trois annonçant la clause vide, redémarrages demandant d'oublier des clauses quelconques ; les réponses doivent rester celles de la force brute et des refus doivent être comptés.

Tests dans Rocq (`vm_compute`) : `spec/TestLrat.v`, `TestSolve.v`, `TestCdcl.v`, `TestCdclRand.v`, `TestDel.v` (suppression de clauses). Les instances de `tests/` viennent de `python3 tools/gen_lrat.py`.

## Mesures

Temps réels en secondes (`scripts/bench.sh`), délai 60 s, un seul essai par mesure ; Ryzen 5 5600G sous WSL2 (10 fils). La machine compilait autre chose pendant la mesure (charge de 11 à 14 sur 10 fils) : les temps sont majorés, à lire comme des ordres de grandeur.

<details>
<summary>Tableau des 25 instances</summary>

| Instance | var. / cl. | Réponse | `ref` | `core` | `fast` | Preuve (pas) | Vérification |
|---|---|---|--:|--:|--:|--:|--:|
| `php_6_5` | 30 / 81 | UNSAT | 0,13 | 0,03 | 0,01 | 145 | 0,01 |
| `php_7_6` | 42 / 133 | UNSAT | 3,38 | 0,59 | 0,07 | 761 | 0,12 |
| `php_8_7` | 56 / 204 | UNSAT | > 60 | 42,6 | 0,89 | 3 611 | 0,95 |
| `php_9_8` | 72 / 297 | UNSAT | > 60 | > 60 | 9,83 | 18 953 | 7,60 |
| `php_10_9` | 90 / 415 | — | · | · | > 60 |  |  |
| `r3_50_1` | 50 / 213 | UNSAT | 0,34 | 0,05 | 0,01 | 72 | 0,02 |
| `r3_50_2` | 50 / 213 | SAT | 0,30 | 0,05 | 0,01 |  |  |
| `r3_50_3` | 50 / 213 | SAT | 0,02 | 0,01 | 0,01 |  |  |
| `r3_75_1` | 75 / 320 | SAT | 4,69 | 0,63 | 0,03 |  |  |
| `r3_75_2` | 75 / 320 | SAT | 2,25 | 0,25 | 0,03 |  |  |
| `r3_75_3` | 75 / 320 | SAT | 1,25 | 0,14 | 0,02 |  |  |
| `r3_90_1` | 90 / 383 | UNSAT | > 60 | 12,7 | 0,06 | 211 | 0,06 |
| `r3_100_1` | 100 / 426 | SAT | 40,1 | 4,00 | 0,06 |  |  |
| `r3_100_2` | 100 / 426 | SAT | 6,36 | 1,18 | 0,02 |  |  |
| `r3_125_1` | 125 / 532 | SAT | 8,53 | 0,98 | 0,09 |  |  |
| `r3_150_1` | 150 / 639 | UNSAT | > 60 | > 60 | 0,46 | 2 324 | 0,77 |
| `r3_175_1` | 175 / 746 | UNSAT | · | · | 1,48 | 4 206 | 1,06 |
| `r3_200_1` | 200 / 852 | UNSAT | · | · | 6,88 | 14 147 | 2,86 |
| `r3_200_2` | 200 / 852 | UNSAT | · | · | 25,0 | 22 460 | 16,4 |
| `r3_225_1` | 225 / 958 | UNSAT | · | · | 15,1 | 22 678 | 10,8 |
| `r3_250_1` | 250 / 1065 | — | · | · | > 60 |  |  |
| `r3_250_2` | 250 / 1065 | — | · | · | > 60 |  |  |
| `sat_250_1` | 250 / 750 | SAT | 1,73 | 0,20 | 0,05 |  |  |
| `sat_500_1` | 500 / 1250 | SAT | 4,85 | 0,16 | 0,06 |  |  |
| `sat_1000_1` | 1000 / 2000 | SAT | 19,7 | 1,10 | 0,25 |  |  |

« Preuve » et « Vérification » concernent `fast` : longueur du certificat et temps d'`aizelin-check`. `·` : non lancé. `php_M_N` : M pigeons dans N trous ; `r3_N_g` : 3-SAT aléatoire à N variables (ratio 4,26) ; `sat_N_g` : 3-SAT aléatoire peu contraint.

Sur les 18 instances lancées avec les trois solveurs, `ref` dépasse le délai sur 4, `core` sur 2, `fast` sur aucune. `fast` dépasse le délai sur `php_10_9` et les deux `r3_250`, avec plus de 360 Mo de mémoire résidente.

</details>

Le tableau des 25 instances ci-dessus a été mesuré sans suppression de clauses.

### Suppression de clauses

Secondes de temps CPU, médiane de 3 passes, solveur plus contrôle du certificat par `aizelin-check` pour UNSAT ; même machine, charge de 4 à 8 sur 10 fils. Mémoire plafonnée à 3,5 Go par exécution. La colonne « Sans » a été mesurée sur la version juste avant l'ajout de la suppression ; sans l'option, la version actuelle écrit les mêmes certificats.

| Instance | Réponse | Sans (défaut) | Avec `--delete-clauses` | Mémoire du contrôle (Mo) |
|---|---|--:|--:|--:|
| `php_8_7` | UNSAT | 0,94 | 0,91 | 40 → 40 |
| `php_9_8` | UNSAT | 9,6 | 8,1 | 244 → 312 |
| `r3_150_1` | UNSAT | 0,54 | 0,60 | 31 → 31 |
| `r3_175_1` | UNSAT | 1,1 | 1,5 | 68 → 71 |
| `r3_200_1` | UNSAT | 8,0 | 5,8 | 208 → 232 |
| `r3_200_2` | UNSAT | 9,1 | 10,2 | 386 → 384 |
| `r3_225_1` | UNSAT | 10,4 | 13,1 | 399 → 478 |
| `r3_225_3` | UNSAT | 52 | 61 | 908 → 1 321 |
| `r3_250_2` | UNSAT | 108 | 188 | 1 942 → 3 242 |
| `php_10_9` | UNSAT | pas de réponse en 400 s (un essai) | 47, **non contrôlé** (plus de 3,5 Go) |  |
| `r3_200_3` | SAT | 0,94 | 0,30 |  |
| `r3_225_2` | SAT | 4,4 | 2,0 |  |
| `r3_250_1` | SAT | 43 | 1,4 |  |
| `sat_500_1` | SAT | 0,01 | 0,01 |  |
| `sat_1000_1` | SAT | 0,03 | 0,03 |  |

Une même exécution varie jusqu'à 6 fois d'une passe à l'autre, en SAT (`r3_225_2`) comme en UNSAT (`r3_225_3` sans suppression : de 15 à 93 s dans le solveur) : un écart entre médianes prouve peu ; ce qui suit vaut à chacune des 3 passes. Les trois réponses SAT ci-dessus qui prennent plus de 0,1 s arrivent plus vite avec la suppression (0,03 à 0,55 fois le temps sans). Quatre instances UNSAT, `r3_175_1`, `r3_200_2`, `r3_225_3` et `r3_250_2`, prennent plus de temps, contrôle du certificat compris (1,02 à 3,14 fois). Les autres écarts en UNSAT changent de signe d'une passe à l’autre. La suppression est donc désactivée par défaut.

## Limites

- La suppression de clauses est désactivée par défaut, n’a lieu qu’aux redémarrages et suit une politique LBD simple ; la preuve entière reste en mémoire jusqu’à son écriture.
- Certificats **RUP** seulement : pas de RAT, donc ni DRAT complet ni prétraitement fondé sur RAT.
- Pas de prétraitement ni de simplification.
- `aizelin-check` demande les indices dans l'ordre d'utilisation, le dernier désignant la clause falsifiée ; une clause « unitaire » avec un littéral en double est refusée.
- L'oracle alloue ses tables selon le plus grand numéro de variable, même clairsemé.
- Le CDCL de référence balaie toutes les clauses avec une affectation en liste : il ne sert qu'aux petites instances.

## Contribuer, citer

Une réponse fausse, un certificat accepté à tort, une phrase plus forte que la preuve ? Ouvrez une [issue](https://github.com/aizelin/aizelin-sat/issues/new/choose), en français ou en anglais. Pour citer ce travail : [CITATION.cff](CITATION.cff).

## Projets liés

Fait partie d'[Aizelin](https://github.com/aizelin/aizelin), un ordinateur RISC-V avec des preuves formelles (portée et écarts ouverts dans son README), mais n'en dépend pas : bibliothèque standard de Rocq seule.

## Licence

[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets comprise. Voir [NOTICE](NOTICE).
