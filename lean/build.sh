#!/usr/bin/env bash
# Check the library, then write the axiom report, axioms_report.txt.
#   ./build.sh              one module at a time, in the order of module_order.txt: 3 GB of free memory are enough
#   ./build.sh --parallel   `lake build`: modules whose imports are built run side by side
# The first form writes each module's time in seconds, and its peak memory in KB where GNU time is installed, to build_times.tsv.
set -eu
cd "$(dirname "$0")"
if [ "${1:-}" = "--parallel" ]; then
  lake build
else
  : > build_times.tsv
  gnu_time=0
  if /usr/bin/time -f '%e' -o /dev/null true 2>/dev/null; then gnu_time=1; fi
  for m in $(sed 's/^/ChainTheory./' module_order.txt) ChainTheory; do
    echo "== $m"
    if [ "$gnu_time" = 1 ]; then
      /usr/bin/time -f "$m\t%e\t%M" -a -o build_times.tsv lake build "+$m"
    else
      start=$(date +%s)
      lake build "+$m"
      printf '%s\t%s\n' "$m" "$(( $(date +%s) - start ))" >> build_times.tsv
    fi
  done
fi
lake env lean ChainTheory/Report.lean > axioms_report.txt
echo "axiom report written: axioms_report.txt"
