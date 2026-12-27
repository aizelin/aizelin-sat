<div align="center">

# aizelin-sat

[Français](README.fr.md) · **English**

**A SAT solver whose every SAT or UNSAT answer is proved right in Rocq.**<br/>
The search is fast and unverified; a proved kernel checks everything it proposes.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![certificates: LRAT (RUP)](https://img.shields.io/badge/certificates-LRAT%20%28RUP%29-283272)

[At a glance](#at-a-glance) · [How it works](#how-it-works) · [Example](#example) · [Theorems](#what-is-proven) · [Trust](#what-is-trusted) · [Build](#build-and-test) · [Measurements](#measurements) · [Limits](#limits)

</div>

---

## At a glance

| | |
|---|---|
| **What it is** | `aizelin-sat`, a SAT solver (CDCL), and `aizelin-check`, an LRAT certificate checker, extracted from Rocq to OCaml |
| **What is proved** | A SAT answer gives a model of the formula that was read; an UNSAT answer comes with an accepted certificate, so the formula has no solution |
| **Axioms** | None: `Print Assumptions` reports "Closed under the global context" for the theorems below |
| **What is trusted** | Rocq and its extraction, OCaml, reading files and printing |
| **What it is for** | Small instances: it does not compete with industrial solvers |

## How it works

<p align="center">
  <img alt="How aizelin-sat works: an unverified OCaml oracle proposes, a kernel proved in Rocq checks each proposal and returns SAT with a model or UNSAT with a certificate that aizelin-check can replay" src="docs/img/how-it-works.en.svg" width="640">
</p>

The oracle picks the decisions and the clauses to learn. The kernel re-checks each proposal: a wrong oracle can prevent an answer, not falsify one.

## Example

Four pigeons in three holes, which has no solution:

```console
$ aizelin-sat tests/php43.cnf --proof p.lrat
s UNSATISFIABLE
$ aizelin-check tests/php43.cnf p.lrat
s VERIFIED
```

With the last line of the certificate removed, `aizelin-check` answers `s NOT VERIFIED` and exits with code 1.

## What is proven

`aizelin-sat` runs `solve_fast` (`spec/Fast.v`), extracted to OCaml. The search is driven by an unverified OCaml oracle; the kernel checks each of its proposals. For **every** oracle:

| Theorem | Statement |
|---|---|
| `solve_fast_unsat_sound` | an answer `Unsat p` implies `lrat_check f p = true` |
| `solve_fast_sat_sound` | an answer `Sat v` implies `sat_cnf v f` |
| `solve_fast_complete` | with no literal 0 and fuel at least (R+1)·`cdcl_bound f`, the answer is never `Unknown` |

`R` is the restart budget and `cdcl_bound f` = 2^(N+2), where N is the number of variables.

| Other theorems | Statement |
|---|---|
| `lrat_check_sound` | `lrat_check f p = true -> unsat f`: no valuation satisfies `f` |
| `lrat_check_fast_eq` | the checker run by `aizelin-check` answers like `lrat_check` |
| `check_strings_sound` | if the check of the two texts succeeds, the formula read by `parse_dimacs` is unsatisfiable (nothing about the format) |
| `parse_dimacs_count` | a formula read from a text has exactly the M clauses announced by `p cnf N M` |
| `solve_cdcl_unsat_sound`, `solve_cdcl_sat_sound`, `solve_cdcl_complete` | the reference CDCL (`--solver ref`) |
| `solve_unsat_sound`, `solve_sat_sound` | a DPLL (`spec/Dpll.v`), not part of the binaries |

`Print Assumptions` reports "Closed under the global context" for these theorems: no axiom.

## What is trusted

- The Rocq kernel, extraction (`ExtrOcamlNatInt`: `nat` becomes `int`; `ExtrOcamlString`), the OCaml compiler and runtime.
- The OCaml code outside the oracle (`solver/main.ml`, `report.ml`, `conv.ml`, `check.ml`): reading files, printing the answer and the model, writing the certificate.
- `parse_dimacs`, extracted from Rocq, defines the formula that is read. The theorems are about it; no specification of the DIMACS format is proven. CR and LF both end a line; `c` lines are comments. The file is rejected unless it has exactly one `p cnf N M` line (N, M natural numbers), before any clause, and exactly M clauses, each ended by `0`; a variable above N is accepted. The trailer of SATLIB instances is ignored: a `%` line followed only by blank or `0` lines; anything else after `%` makes the file rejected. LRAT needs no header, and its `p` lines are ignored. `aizelin-sat` refuses a variable number, or an N, above 100,000,000.

An UNSAT certificate can be checked again on its own with `aizelin-check`.

**The oracle** (`solver/oracle.ml`, `solver/adapter.ml`) cannot make an answer wrong: learned clauses go through the RUP checker, propagations, decisions and backjumps are re-checked, a model is evaluated on the formula. It can still slow the solver down (a rejected proposal costs one fallback step, a scan of the clauses; at most 2^30 useless restarts), exhaust memory, loop or raise an exception, in which case there is no answer. The theorems are about pure oracles; the OCaml oracle updates its state in place, but the kernel only hands that state back to it and reads nothing but its answers.

## Build and test

Linux or WSL, an opam switch with Rocq 9.2 and `ocamlfind`, Python 3. `ROCQ_BIN` points to the directory of `rocq` (default: `~/.opam/riscv-verified/bin`).

```sh
bash scripts/build.sh          # proofs, log in build/log.txt
bash scripts/solver-build.sh   # extraction and binaries in build/bin/
bash scripts/test-solver.sh    # tests; options: --solver fast|core|ref, --small
bash scripts/bench.sh          # measurements in build/bench/
```

```
aizelin-sat FILE.cnf [--proof OUT.lrat] [--stats] [--solver fast|core|ref] [--delete-clauses]
aizelin-check FILE.cnf FILE.lrat
```

`aizelin-sat` exit codes: 10 SAT, 20 UNSAT, 0 UNKNOWN, 1 error. The parsers being recursive, the binaries raise their own stack limit at startup (unlimited, else the hard limit; through `/bin/sh`).

- `fast` (default): oracle with two watched literals, VSIDS, 1-UIP, Luby restarts. No clause is deleted unless `--delete-clauses` is given (no effect with `core` and `ref`): at restarts, the oracle then asks to drop half of the learned clauses with the highest LBD (binary, LBD <= 2 and reason clauses are kept). The kernel refuses a list naming an input clause or the reason of a current assignment; any other number is accepted and written in the certificate, even one naming no clause (no effect for the checker).
- `core`: the kernel without an oracle, each step scans the clauses.
- `ref`: `solve_cdcl`, the CDCL written entirely in Rocq. It gives no answer within 1800 s on the 20,000-variable satisfiable formula of the tests, which is therefore skipped for it.

The tests compare answers with brute force, have every UNSAT certificate re-checked by `aizelin-check` and evaluate every model. `aizelin-liar` (test only) runs the kernel against lying oracles: every learned clause falsified, answers of any kind falsified, two answers out of three claiming the empty clause, restarts asking to delete arbitrary clauses; the answers must still match brute force and rejections must be counted.

Tests inside Rocq (`vm_compute`): `spec/TestLrat.v`, `TestSolve.v`, `TestCdcl.v`, `TestCdclRand.v`, `TestDel.v` (clause deletion). The instances in `tests/` come from `python3 tools/gen_lrat.py`.

## Measurements

Wall-clock seconds (`scripts/bench.sh`), 60 s timeout, a single run per measurement; Ryzen 5 5600G under WSL2 (10 threads). The machine was compiling other things during the run (load 11 to 14 on 10 threads): times are inflated and should be read as orders of magnitude.

<details>
<summary>Table of the 25 instances</summary>

| Instance | var. / cl. | Answer | `ref` | `core` | `fast` | Proof (steps) | Check |
|---|---|---|--:|--:|--:|--:|--:|
| `php_6_5` | 30 / 81 | UNSAT | 0.13 | 0.03 | 0.01 | 145 | 0.01 |
| `php_7_6` | 42 / 133 | UNSAT | 3.38 | 0.59 | 0.07 | 761 | 0.12 |
| `php_8_7` | 56 / 204 | UNSAT | > 60 | 42.6 | 0.89 | 3,611 | 0.95 |
| `php_9_8` | 72 / 297 | UNSAT | > 60 | > 60 | 9.83 | 18,953 | 7.60 |
| `php_10_9` | 90 / 415 | — | · | · | > 60 |  |  |
| `r3_50_1` | 50 / 213 | UNSAT | 0.34 | 0.05 | 0.01 | 72 | 0.02 |
| `r3_50_2` | 50 / 213 | SAT | 0.30 | 0.05 | 0.01 |  |  |
| `r3_50_3` | 50 / 213 | SAT | 0.02 | 0.01 | 0.01 |  |  |
| `r3_75_1` | 75 / 320 | SAT | 4.69 | 0.63 | 0.03 |  |  |
| `r3_75_2` | 75 / 320 | SAT | 2.25 | 0.25 | 0.03 |  |  |
| `r3_75_3` | 75 / 320 | SAT | 1.25 | 0.14 | 0.02 |  |  |
| `r3_90_1` | 90 / 383 | UNSAT | > 60 | 12.7 | 0.06 | 211 | 0.06 |
| `r3_100_1` | 100 / 426 | SAT | 40.1 | 4.00 | 0.06 |  |  |
| `r3_100_2` | 100 / 426 | SAT | 6.36 | 1.18 | 0.02 |  |  |
| `r3_125_1` | 125 / 532 | SAT | 8.53 | 0.98 | 0.09 |  |  |
| `r3_150_1` | 150 / 639 | UNSAT | > 60 | > 60 | 0.46 | 2,324 | 0.77 |
| `r3_175_1` | 175 / 746 | UNSAT | · | · | 1.48 | 4,206 | 1.06 |
| `r3_200_1` | 200 / 852 | UNSAT | · | · | 6.88 | 14,147 | 2.86 |
| `r3_200_2` | 200 / 852 | UNSAT | · | · | 25.0 | 22,460 | 16.4 |
| `r3_225_1` | 225 / 958 | UNSAT | · | · | 15.1 | 22,678 | 10.8 |
| `r3_250_1` | 250 / 1065 | — | · | · | > 60 |  |  |
| `r3_250_2` | 250 / 1065 | — | · | · | > 60 |  |  |
| `sat_250_1` | 250 / 750 | SAT | 1.73 | 0.20 | 0.05 |  |  |
| `sat_500_1` | 500 / 1250 | SAT | 4.85 | 0.16 | 0.06 |  |  |
| `sat_1000_1` | 1000 / 2000 | SAT | 19.7 | 1.10 | 0.25 |  |  |

"Proof" and "Check" are for `fast`: certificate length and `aizelin-check` time. `·`: not run. `php_M_N`: M pigeons in N holes; `r3_N_s`: random 3-SAT with N variables (ratio 4.26); `sat_N_s`: under-constrained random 3-SAT.

On the 18 instances run with all three solvers, `ref` times out on 4, `core` on 2, `fast` on none. `fast` times out on `php_10_9` and both `r3_250`, using more than 360 MB of resident memory.

</details>

The table of 25 instances above was measured without clause deletion.

### Clause deletion

Median CPU seconds over 3 passes, solver plus certificate check by `aizelin-check` for UNSAT; same machine, load 4 to 8 on 10 threads. Each instance ran with a memory cap of 3.5 GB. The "Off" column was measured on the version just before deletion was added; without the option, the current version writes the same certificates.

| Instance | Answer | Off (default) | With `--delete-clauses` | Checker memory (MB) |
|---|---|--:|--:|--:|
| `php_8_7` | UNSAT | 0.94 | 0.91 | 40 → 40 |
| `php_9_8` | UNSAT | 9.6 | 8.1 | 244 → 312 |
| `r3_150_1` | UNSAT | 0.54 | 0.60 | 31 → 31 |
| `r3_175_1` | UNSAT | 1.1 | 1.5 | 68 → 71 |
| `r3_200_1` | UNSAT | 8.0 | 5.8 | 208 → 232 |
| `r3_200_2` | UNSAT | 9.1 | 10.2 | 386 → 384 |
| `r3_225_1` | UNSAT | 10.4 | 13.1 | 399 → 478 |
| `r3_225_3` | UNSAT | 52 | 61 | 908 → 1,321 |
| `r3_250_2` | UNSAT | 108 | 188 | 1,942 → 3,242 |
| `php_10_9` | UNSAT | no answer in 400 s (one try) | 47, **not checked** (over 3.5 GB) |  |
| `r3_200_3` | SAT | 0.94 | 0.30 |  |
| `r3_225_2` | SAT | 4.4 | 2.0 |  |
| `r3_250_1` | SAT | 43 | 1.4 |  |
| `sat_500_1` | SAT | 0.01 | 0.01 |  |
| `sat_1000_1` | SAT | 0.03 | 0.03 |  |

The same run varies by up to 6 times between passes, for SAT (`r3_225_2`) as for UNSAT (`r3_225_3` without deletion: 15 to 93 s in the solver), so a gap between medians proves little; what follows holds in each of the 3 passes. The three SAT answers above that take more than 0.1 s come faster with deletion (0.03 to 0.55 times the time without). Four UNSAT instances, `r3_175_1`, `r3_200_2`, `r3_225_3` and `r3_250_2`, take longer, certificate check included (1.02 to 3.14 times). The other UNSAT gaps change sign from one pass to another. Hence deletion is off by default.

## Limits

- Clause deletion is off by default, happens only at restarts and follows a simple LBD policy; the whole proof stays in memory until it is written.
- **RUP** certificates only: no RAT, hence neither full DRAT nor RAT-based preprocessing.
- No preprocessing or simplification.
- `aizelin-check` needs the hints in order of use, the last one naming the falsified clause; a "unit" clause with a repeated literal is rejected.
- The oracle sizes its tables by the largest variable number, even if numbering is sparse.
- The reference CDCL scans every clause with a list assignment: it is only for small instances.

## Contributing, citing

A wrong answer, a certificate accepted by mistake, or a sentence stronger than the proof? Open an [issue](https://github.com/aizelin/aizelin-sat/issues/new/choose), in English or French. To cite this work, use [CITATION.cff](CITATION.cff).

## Related projects

Part of [Aizelin](https://github.com/aizelin/aizelin), a RISC-V computer with formal proofs (scope and open gaps in its README), but independent of it: Rocq standard library only.

## License

[Apache License 2.0](LICENSE): free use, commercial included; patent grant included. See [NOTICE](NOTICE).
