#!/usr/bin/env bash
# Pinned build of the addendum using the clean wheel replay as a dependency.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=${1:?pass the built FormalConjectures path}
wheel=${2:-"$src/build-clean-b"}
work=${3:-"$src/modular-check"}
mkdir -p "$work"; work=$(cd "$work" && pwd); wheel=$(cd "$wheel" && pwd)
exec > >(tee "$work/modular-kernel.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH"; cd "$base"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
export ELAN_TOOLCHAIN="$(<lean-toolchain)"; libs=$(lake env printenv LEAN_PATH); export LEAN_PATH="$work:$wheel:$libs"
cd "$work"; cp "$src/Profinite421.lean" .; cmp "$src/Wheel421.lean" "$wheel/Wheel421.lean"
lean -j 1 -M 5200 --tstack=100000 -DmaxHeartbeats=3000000 -o Profinite421.olean Profinite421.lean
if [[ -f "$src/ProfiniteAudit.lean" ]]; then lean -j 1 "$src/ProfiniteAudit.lean"; fi
"$(lean --print-prefix)/bin/leanchecker" Profinite421
printf 'kernel replay passed: Profinite421\n'
