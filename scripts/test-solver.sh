#!/bin/bash
# Compile puis teste le solveur et le vérificateur (WSL). Usage : scripts/test-solver.sh [--solver fast|core|ref] [--small]
# Instances engendrées dans build/inst/test/ ; dernière ligne : PASS ou FAIL, avec le compte.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
ulimit -s unlimited 2>/dev/null || true
bash scripts/solver-build.sh || { echo "FAIL (compilation)"; exit 1; }
python3 tools/test_solver.py "$@"
