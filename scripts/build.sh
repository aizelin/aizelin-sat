#!/bin/bash
# Compile les fichiers de _CoqProject, un à la fois (WSL, switch opam riscv-verified). Usage : scripts/build.sh
# Sortie détaillée dans build/log.txt ; seules les dernières lignes sont affichées.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ROCQ_BIN=${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}
export PATH="$ROCQ_BIN:$PATH"
cd "$root"
mkdir -p build && : > build/log.txt
rc=0
for f in $(grep '\.v$' _CoqProject); do
  if rocq compile -w -deprecated-since-9.0 -Q spec AizelinSAT "$f" >> build/log.txt 2>&1; then
    echo "ok $f"
  else
    echo "ECHEC $f"; rc=1; break
  fi
done
tail -n 80 build/log.txt
[ $rc -eq 0 ] && echo PASS || echo FAIL
exit $rc
