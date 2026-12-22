#!/bin/bash
# Extrait puis compile aizelin-sat, aizelin-check et aizelin-liar (oracle menteur, pour les tests).
# Linux ou WSL, switch opam riscv-verified (ou ROCQ_BIN). Usage : scripts/solver-build.sh
# Binaires dans build/bin/. PROF=1 : binaire profilé pour gprof dans build/prof/.
# Exécution : les analyseurs extraits sont récursifs ; sur de gros fichiers, faire `ulimit -s unlimited` avant.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ROCQ_BIN=${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}
export PATH="$ROCQ_BIN:$PATH"
cd "$root"
ulimit -s unlimited 2>/dev/null || true
mkdir -p build/extract
: > build/extract.log

rocq_compile() {
  rocq compile -w -deprecated-since-9.0,-extraction-opaque-accessed -Q spec AizelinSAT "$1" >> build/extract.log 2>&1 \
    || { tail -n 40 build/extract.log; echo "ECHEC $1"; exit 1; }
}

# Dépendances de l'extraction : compilées seulement si absentes ou périmées (ordre des dépendances).
redo=0
for f in Lrat Dpll Dimacs Analyze Trace Normalize Cdcl Termination Fast; do
  if [ $redo -eq 1 ] || [ ! -f "spec/$f.vo" ] || [ "spec/$f.v" -nt "spec/$f.vo" ]; then
    rocq_compile "spec/$f.v"
    redo=1
  fi
done
rocq_compile spec/Extract.v

if [ "${PROF:-0}" = 1 ]; then
  obj=build/prof/obj; bin=build/prof; opt=(-ccopt -pg)
else
  obj=build/obj; bin=build/bin; opt=()
fi
mkdir -p "$obj" "$bin"
cp build/extract/sat_core.ml build/extract/sat_core.mli solver/{conv,oracle,adapter,report,main,check,liar}.ml solver/oracle.mli "$obj/"
cd "$obj"
ocamlfind ocamlopt -w -a -c sat_core.mli
ocamlfind ocamlopt -w -a -c sat_core.ml
ocamlfind ocamlopt -c conv.ml
ocamlfind ocamlopt -c oracle.mli
ocamlfind ocamlopt -c oracle.ml
ocamlfind ocamlopt -c adapter.ml
ocamlfind ocamlopt -c report.ml
ocamlfind ocamlopt -c main.ml
ocamlfind ocamlopt -c check.ml
ocamlfind ocamlopt -c liar.ml
ocamlfind ocamlopt "${opt[@]}" sat_core.cmx conv.cmx oracle.cmx adapter.cmx report.cmx main.cmx -o "$root/$bin/aizelin-sat"
ocamlfind ocamlopt "${opt[@]}" sat_core.cmx conv.cmx check.cmx -o "$root/$bin/aizelin-check"
ocamlfind ocamlopt "${opt[@]}" sat_core.cmx conv.cmx oracle.cmx adapter.cmx report.cmx liar.cmx -o "$root/$bin/aizelin-liar"
echo "ok $bin/aizelin-sat $bin/aizelin-check $bin/aizelin-liar"
