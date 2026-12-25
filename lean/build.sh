#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake. Then print
# the axioms of the main theorems and replay every module in Lean's kernel (leanchecker).
# The defaults are paths on the machine where the proof was checked; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
# Every module is compiled with warnings as errors, except Challenge.lean, which states the five
# theorems with `sorry` on purpose: its only allowed output is the five "declaration uses `sorry`"
# warnings. The script stops at the first failure; it ends with "leanchecker: ok" on success.
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
BIN=$(dirname "$LEAN")
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')
# All modules, in dependency order.
MODS="C24.Defs C24.Clifford C24.Blocks C24.Code C24.Converse C24.Attain C24.Main C24.DefsMore
  C24.MoreSigns C24.MoreSuff C24.MoreOrdinary C24.MoreClifford C24.MoreCode C24.MoreConverse
  C24.MoreAssembly C24.MainMore Challenge Solution"
# The five compared theorems, then the main results they rest on.
THMS="C24.fiveBitCode C24.pointwiseConjecture_false C24.biasRegion C24.conjectureThreshold
  C24.pointwiseConjecture_iff C24.qubitCode_isQRAC C24.qubitCode_decodable
  C24.qubitCode_converse C24.qubitCode_attained C24.bound_gt C24.converse C24.ten_errors
  C24.signed_sum_le C24.best_isPOVM C24.best_error C24.test_isPOVM C24.test_success C24.code_density
  C24.bloch_posSemidef C24.gam_clifford C24.pauli_clifford C24.guaranteedOn_of_sum_le
  C24.sum_le_of_guaranteedOn C24.necessity C24.card_le C24.conjecture_holds C24.conjecture_fails
  C24.sufficiency C24.joint_isPOVM C24.joint_bias C24.converseN C24.embed C24.codeN_density
  C24.testN_isPOVM C24.testN_bias C24.exists_clifford_n C24.trace_mul_sum_le C24.ordTest_bias
  C24.ordState_density"
mkdir -p build
TMP=$(mktemp -d "$PWD/build/tmp.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

for M in $MODS; do
  F=${M//.//}
  WAE=true; [ "$M" = Challenge ] && WAE=false
  mkdir -p "build/$(dirname "$F")"
  if ! nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=$WAE \
      -o "build/$F.olean" -i "build/$F.ilean" "$F.lean" > "$TMP/log" 2>&1; then
    cat "$TMP/log"; echo "$M: FAILED"; exit 1
  fi
  cat "$TMP/log"
  if [ "$M" = Challenge ]; then
    other=$(grep -vc 'warning: declaration uses .sorry.$' "$TMP/log" || true)
    sorries=$(grep -c 'warning: declaration uses .sorry.$' "$TMP/log" || true)
    if [ "$other" != 0 ] || [ "$sorries" != 5 ]; then
      echo "Challenge: FAILED (only the five warnings about its deliberate sorry are allowed)"
      exit 1
    fi
  fi
  echo "$M: ok"
done

# Axioms, in the environment of Solution.lean (from a temporary file, deleted on exit).
{ echo "import Solution"; for T in $THMS; do echo "#print axioms $T"; done; } > "$TMP/Axioms.lean"
nice -n 19 "$LEAN" -j1 "$TMP/Axioms.lean" | tee "$TMP/axioms"
n=$(grep -cE 'depends on axioms|does not depend on any axioms' "$TMP/axioms" || true)
if [ "$n" != "$(echo $THMS | wc -w)" ]; then
  echo "axioms: FAILED (report incomplete)"; exit 1
fi
if tr '\n' ' ' < "$TMP/axioms" | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' |
    grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
  echo "axioms: FAILED (the axioms listed above are not standard)"; exit 1
fi
echo "axioms: ok (propext, Classical.choice, Quot.sound only)"

# Replay each module in the kernel, one module per run. leanchecker looks for a program named lean
# on the PATH.
for M in $MODS; do
  PATH=$BIN:$PATH nice -n 19 "$BIN/leanchecker" "$M"
  echo "$M: replayed"
done
echo "leanchecker: ok"
