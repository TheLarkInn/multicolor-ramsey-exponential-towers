#!/usr/bin/env bash
# Verifies the archive. Usage: bash verify_all.sh [--lean]
set -euo pipefail
cd "$(dirname "$0")"

echo "== SHA-256 manifest"
sha256sum --quiet -c SHA256SUMS.txt
echo "PASS: $(wc -l < SHA256SUMS.txt) files match"

echo "== Lean source scan"
modules=$(ls lean/*.lean | wc -l)
if grep -nEw 'sorry|admit|native_decide|unsafe|implemented_by|extern' lean/*.lean || grep -nE '^[[:space:]]*axiom[[:space:]]' lean/*.lean; then
  echo "FAIL: unfinished proof or added axiom" >&2; exit 1
fi
theorems=$(grep -h '^#print axioms' lean/*.lean | wc -l)
[ "$modules" -eq 13 ] && [ "$theorems" -eq 93 ] || { echo "FAIL: expected 13 modules and 93 theorems" >&2; exit 1; }
echo "PASS: $modules modules, $theorems theorems, no sorry, admit, native_decide or axiom"

echo "== Finite colorings"
build=".build"; rm -rf "$build"; mkdir "$build"
trap 'rm -rf "$build"' EXIT
"${CXX:-g++}" -O3 -std=c++20 -fopenmp verifiers/verify_catalog.cpp -o "$build/verify_catalog"
"$build/verify_catalog" verifiers/data

echo "== Second verifier"
python3 verifiers/standalone/run_all.py "$build/verify_catalog" verifiers/data "$build/work" | tail -n 1

echo "== Comparison colorings"
python3 verifiers/check_comparisons.py

if [ "${1:-}" = "--lean" ]; then
  echo "== Lean kernel"
  cd lean
  for f in *.lean; do
    out=$(lake env lean "$f" 2>&1) || { echo "$out"; echo "FAIL: $f" >&2; exit 1; }
    if echo "$out" | grep -E 'error|warning|sorryAx|ofReduceBool'; then echo "FAIL: $f" >&2; exit 1; fi
    if echo "$out" | grep 'depends on axioms' | sed 's/.*\[\(.*\)\]/\1/' | tr -d ' ' | tr ',' '\n' | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
      echo "FAIL: unexpected axiom in $f" >&2; exit 1
    fi
    echo "PASS: $f ($(echo "$out" | grep -cE 'depends on axioms|does not depend') theorems)"
  done
else
  echo "Lean proofs were not rerun. Use: bash verify_all.sh --lean"
fi
echo "ALL REQUESTED CHECKS PASSED"
