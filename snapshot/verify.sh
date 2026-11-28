#!/usr/bin/env bash
set -euo pipefail
proof_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
fc=${OMA_FC:-"$HOME/MathLab/open-math-agents1/.oma/formal-conjectures"}
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc" rev-parse HEAD)" = "$pin"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
cd "$fc"
lake env lean --version
for module in Rejection WitnessBounds Greedy BallotDyck Words Exceptional Leading Counts Cover Box Limits Theorem Remainder; do
  file="$proof_dir/$module.lean"
  echo "Checking $module"
  if ! lake env lean --root="$proof_dir" -o "$build/$module.olean" "$file" >"$build/$module.log" 2>&1; then
    cat "$build/$module.log"
    exit 1
  fi
  if grep -Eq "declaration uses 'sorry'|sorryAx|ofReduceBool" "$build/$module.log"; then
    cat "$build/$module.log"
    exit 1
  fi
  awk '/depends on axioms:/ { print; if ($0 !~ /depends on axioms: \[propext, Classical.choice, Quot.sound\]$/) exit 1 }' "$build/$module.log"
done
for theorem in finite_improved box_ratio improved_coefficient strict_improvement ternary_coefficient; do
  grep -F "'MathLab.GreedyBh.$theorem' depends on axioms:" "$build/Theorem.log" >/dev/null
done
grep -F "'MathLab.GreedyBh.greedy_bound_with_remainder' depends on axioms:" "$build/Remainder.log" >/dev/null
python3 "$proof_dir/check_combinatorics.py"
