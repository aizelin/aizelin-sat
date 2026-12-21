# aizelin-sat

[Français](README.md) · **English**

Aizelin project 9: a verified SAT solver in Rocq (standard library only), independent of the RISC-V stack.

## Status (milestone 1)
- `spec/Lrat.v`: **LRAT (RUP fragment)** certificate checker (additions with hint chains, deletions) over DIMACS-style integer literals, clause database in `PositiveMap`. Main theorem `lrat_check_sound : lrat_check f p = true -> unsat f`, where `unsat f` means no valuation satisfies every clause of `f`.
- `spec/Dimacs.v`: DIMACS and LRAT text reader (`c`/`p` lines ignored, negative hints = RAT rejected) and `check_strings_sound`.
- `spec/TestLrat.v` (`vm_compute`): pigeonhole 3→2 (9 clauses), 4→3 (22), 5→4 (45), random 3-SAT with 12 variables and 70 clauses; nine rejected cases.
- `Print Assumptions`: closed under the global context.

Limits: no RAT; a unit clause with a repeated literal is rejected (conservative).

Instances in `tests/` come from `python3 tools/gen_lrat.py`. Build: `bash scripts/build.sh` in WSL with Rocq 9.2.

Solvers: `spec/Dpll.v` (DPLL, `solve_unsat_sound`, `solve_sat_sound`), `spec/Analyze.v` (1-UIP conflict analysis, `analyze_uip`, `learn_implied`), `spec/Cdcl.v` (CDCL with learning, non-chronological backjumping and explicit fuel; `solve_cdcl_unsat_sound`, `solve_cdcl_sat_sound`). Every learned clause goes through the checker's `add_ok` before entering the database, so soundness does not depend on the analysis. Completeness is not proved.

Next: two-watched-literal propagation, decision heuristic, clause deletion; extraction or bedrock2.

## Licence
[Apache License 2.0](LICENSE).
