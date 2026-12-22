#!/bin/bash
# Chronomètre les trois solveurs (ref, core, fast) sur un jeu fixe déterministe (WSL).
# Usage : scripts/bench.sh [NOM]      tableau dans build/bench/NOM.tsv (défaut : bench)
# TIMEOUT : secondes par résolution (défaut 60). Le temps du vérificateur est limité de même.
# Les solveurs sont lancés à la suite sur chaque instance, pour subir la même charge de la machine.
# Les mesures se font sur une copie dans /tmp (évite la lenteur du disque Windows sous WSL).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
ulimit -s unlimited 2>/dev/null || true
TIMEOUT=${TIMEOUT:-60}
out="$root/build/bench/${1:-bench}.tsv"
inst="$root/build/inst/bench"
mkdir -p "$root/build/bench" "$inst"
[ -x build/bin/aizelin-sat ] && [ -x build/bin/aizelin-check ] || bash scripts/solver-build.sh || exit 1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp build/bin/aizelin-sat build/bin/aizelin-check "$tmp/"

# nom, solveurs, puis les arguments de tools/gen_cnf.py
set_instances() {
  cat <<'EOT'
php_6_5 ref,core,fast php 6 5
php_7_6 ref,core,fast php 7 6
php_8_7 ref,core,fast php 8 7
php_9_8 ref,core,fast php 9 8
php_10_9 fast php 10 9
r3_50_1 ref,core,fast rand3 50 4.26 1
r3_50_2 ref,core,fast rand3 50 4.26 2
r3_50_3 ref,core,fast rand3 50 4.26 3
r3_75_1 ref,core,fast rand3 75 4.26 1
r3_75_2 ref,core,fast rand3 75 4.26 2
r3_75_3 ref,core,fast rand3 75 4.26 3
r3_90_1 ref,core,fast rand3 90 4.26 1
r3_100_1 ref,core,fast rand3 100 4.26 1
r3_100_2 ref,core,fast rand3 100 4.26 2
r3_125_1 ref,core,fast rand3 125 4.26 1
r3_150_1 ref,core,fast rand3 150 4.26 1
r3_175_1 fast rand3 175 4.26 1
r3_200_1 fast rand3 200 4.26 1
r3_200_2 fast rand3 200 4.26 2
r3_225_1 fast rand3 225 4.26 1
r3_250_1 fast rand3 250 4.26 1
r3_250_2 fast rand3 250 4.26 2
sat_250_1 ref,core,fast rand3 250 3.0 1
sat_500_1 ref,core,fast rand3 500 2.5 1
sat_1000_1 ref,core,fast rand3 1000 2.0 1
EOT
}

# [timed CMD...] : positionne rc, secs (temps réel), cpu (utilisateur + système, moins sensible à la charge)
# et rss (Mo de mémoire résidente maximale).
timed() {
  /usr/bin/time -f "%e %U %S %M" -o "$tmp/time" timeout "$TIMEOUT" "$@" > "$tmp/out" 2> "$tmp/err"
  rc=$?
  local u s
  read -r secs u s rss < <(tail -n 1 "$tmp/time")
  cpu=$(awk -v u="$u" -v s="$s" 'BEGIN { printf "%.2f", u + s }')
  rss=$((rss / 1024))
}

{
  echo "# $(date '+%F %T')  délai ${TIMEOUT} s  charge $(cut -d' ' -f1-3 /proc/loadavg)  $(nproc) fils"
  printf 'instance\tvars\tclauses\tsolveur\tresultat\tsolve_s\tsolve_cpu_s\trss_Mo\tpas_preuve\toctets_preuve\tcheck_s\tcheck\n'
} | tee "$out"

while read -r name solvers kind args; do
  python3 tools/gen_cnf.py $kind $args > "$inst/$name.cnf" || exit 1
  cp "$inst/$name.cnf" "$tmp/i.cnf"
  read -r _ _ vars clauses < "$tmp/i.cnf"
  for solver in ${solvers//,/ }; do
    rm -f "$tmp/i.lrat"
    timed "$tmp/aizelin-sat" "$tmp/i.cnf" --proof "$tmp/i.lrat" --solver "$solver"
    solve=$secs; solve_cpu=$cpu; mem=$rss; steps=-; bytes=-; check_s=-; check=-
    case $rc in
      10) res=SAT ;;
      20) res=UNSAT ;;
      0) res=UNKNOWN ;;
      124) res=DELAI ;;
      *) res="ERREUR_$rc" ;;
    esac
    if [ $rc -eq 20 ]; then
      steps=$(wc -l < "$tmp/i.lrat"); bytes=$(stat -c %s "$tmp/i.lrat")
      timed "$tmp/aizelin-check" "$tmp/i.cnf" "$tmp/i.lrat"
      check_s=$secs
      case $rc in 0) check=OK ;; 124) check=DELAI ;; *) check="REFUS_$rc" ;; esac
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
      "$name" "$vars" "$clauses" "$solver" "$res" "$solve" "$solve_cpu" "$mem" "$steps" "$bytes" "$check_s" "$check" | tee -a "$out"
  done
done < <(set_instances)
echo "# charge en fin de mesure $(cut -d' ' -f1-3 /proc/loadavg)" | tee -a "$out"
echo "tableau : $out"
