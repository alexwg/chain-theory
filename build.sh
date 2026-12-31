#!/bin/sh
# ./build.sh program | paper | lean | all
set -eu
here=$(cd "$(dirname "$0")" && pwd)

program() {
  cd "$here/program"
  python3 chain_theory.py
  python3 test_no_measured_number.py
}

paper() {
  cd "$here/paper"
  for pass in 1 2 3; do
    pdflatex -interaction=nonstopmode -halt-on-error entangled-pairs.tex > /dev/null ||
      { grep -A 6 '^!' entangled-pairs.log; exit 1; }
  done
  if grep -E 'undefined|Rerun to get|may have changed' entangled-pairs.log; then exit 1; fi
  echo "paper/entangled-pairs.pdf"
}

lean() {
  cd "$here/lean"
  ./build.sh
  python3 audit.py
}

case "${1:-}" in
  program | paper | lean) "$1" ;;
  all) (program); (paper); (lean) ;;
  *) echo "usage: ./build.sh program | paper | lean | all"; exit 2 ;;
esac
