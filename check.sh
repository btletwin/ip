#!/bin/sh
# Use the workspace toolchain when available. On a fresh checkout elan
# reads the pinned lean-toolchain files.
set -eu
cd "$(dirname "$0")"
if [ -x "$PWD/tmp/toolchain/bin/lake" ]; then
  export PATH="$PWD/tmp/toolchain/bin:$PATH"
fi

check_proofs() {
  report=$(lake env lean "$1") || { printf '%s\n' "$report"; exit 1; }
  printf '%s\n' "$report"
  case "$report" in
    *sorryAx*|*Lean.ofReduceBool*|*Lean.trustCompiler*) exit 1 ;;
  esac
}

lake build
check_proofs Tests/Audit.lean
lake env lean Tests/Smoke.lean
printf '%s\n' 'All solver regressions passed.'
(
  cd Geometry
  lake build
  check_proofs Audit.lean
  lake env lean Smoke.lean
  printf '%s\n' 'All geometric computation regressions passed.'
)
