(** Extraction OCaml du solveur et du vérificateur vers [build/extract] (engendré, non suivi).
    Hors _CoqProject : compilé depuis la racine par [scripts/solver-build.sh], qui crée le répertoire.
    Base de confiance ajoutée par l'extraction : [nat] devient [int] (les valeurs restent petites ; carburant
    [max_int] pour [solve_cdcl], celui de [solve_fast] est un [positive]), [ascii] devient [char] et [string] devient [char list]. [Z] et [positive] restent les types Rocq. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
From AizelinSAT Require Import Lrat Dimacs Cdcl Fast.

Set Extraction Output Directory "build/extract".
Extraction "sat_core.ml" solve_cdcl solve_fast lrat_check_fast parse_dimacs dimacs_header parse_lrat.
