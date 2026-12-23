#!/usr/bin/env bash
# The tables of a folder against the theorems of check_formulas.py, and short runs of the program against the tables.
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --release --locked
python3 scripts/check_formulas.py "$1"/*.txt.gz
for x in "3 40" "5 70" "7 100" "11 150" "13 180" "17 250" "19 300" "23 400"; do
  read -r p top <<< "$x"
  # A run to a smaller degree gives the same lines, up to that degree.
  diff <(target/release/oddnov "$p" "$top" 2> /dev/null | awk '/^[EG]/') \
       <(gzip -dc "$1/$p.txt.gz" | awk -v top="$top" '/^[EG]/ && $3 <= top') > /dev/null || { echo "p = $p: the run to t = $top differs from the table"; exit 1; }
  echo "p = $p: the run to t = $top agrees with the table"
done
