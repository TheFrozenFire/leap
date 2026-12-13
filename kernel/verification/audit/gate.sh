#!/usr/bin/env bash
# Gate one checked-out integration round with stock Lean on a Boat proof VM. Usage: gate.sh OUT PREV
#
# OUT receives the logs, `status` (one `step-exit=` line per step), `open-names.txt` and `verdict`. PREV is the
# previous round's OUT; its `open-names.txt` and `imports.log` are the baseline. LEANCHECK lists the modules replayed
# by stock `leanchecker`. The exit status is 0 only when every blocking check passes, and `verdict` names each failed
# check. Open names that enter or leave are reported in `open-added.txt` and `open-removed.txt` for review.
set -uo pipefail

[[ $# == 2 && -n $1 && -n $2 ]] || exit 2
mkdir -p "$1" || exit 2
out=$(realpath "$1") || exit 2
prev=$(realpath -e "$2") || exit 2
[[ $out != "$prev" && -s $prev/open-names.txt && -f $prev/imports.log ]] || exit 2
[[ -n ${LEANCHECK:-} ]] || exit 2
root=$(git rev-parse --show-toplevel) || exit 2
cd "$root/kernel/verification/refinement" || exit 2
head=$(git rev-parse HEAD) || exit 2

EXTRA="Layered ReleaseAudit.Claims ReleaseAudit.Statement ReleaseAudit.TransferImports TransferProofs
  Layered.Stateful.DagSim Layered.Stateful.PureSim Layered.Host.PureM6 Layered.Stateful.KernelSound"
# Axioms a theorem may depend on besides `sorryAx`, which the open-name list accounts for.
ALLOWED_AXIOMS="propext Classical.choice Quot.sound core.mem.size_of"

echo "HEAD $head" >"$out/status"
failed=()
record() { echo "$1-exit=$2" >>"$out/status"; }
check() {
  local name=$1 log=$2
  shift 2
  "$@" >"$out/$log" 2>&1
  local status=$?
  record "$name" "$status"
  [[ $status == 0 ]] || failed+=("$name")
}

check stamp-control stamp-control.log python3 -I ../audit/fixtures/closure-stamp.py
check stamp stamp.log python3 -I ../audit/check-closure-stamp.py HEAD
check source-imports source-imports.log python3 -I ../audit/check-imports.py HEAD
check setup setup.log bash ../aeneas/extract-refinement.sh --setup-only

lake build >"$out/default.log" 2>&1
record default $?
# shellcheck disable=SC2086
lake build $EXTRA >"$out/extra.log" 2>&1
record extra $?
# The only build error allowed is TransferImports' count of theorems reaching `sorryAx`.
grep -h '^error' "$out/default.log" "$out/extra.log" |
  grep -v -e 'refinement theorems reach sorryAx\.$' -e '^error: build failed$' >"$out/build-errors.txt"
if [[ -s $out/build-errors.txt ]]; then failed+=(build-errors); fi
grep -h 'reaches sorryAx' "$out/default.log" "$out/extra.log" |
  sed -E 's/.*: (.*) reaches sorryAx.*/\1/' | sort -u >"$out/open-names.txt"
[[ -s $out/open-names.txt ]] || failed+=(open-names)
comm -13 "$prev/open-names.txt" "$out/open-names.txt" >"$out/open-added.txt"
comm -23 "$prev/open-names.txt" "$out/open-names.txt" >"$out/open-removed.txt"
grep -h 'depends on axioms' "$out/default.log" "$out/extra.log" | sed -E 's/.*axioms: \[(.*)\].*/\1/' |
  tr ',' '\n' | tr -d ' ' | grep -v '^$' | sort -u >"$out/axioms.txt"
grep -vxF -e sorryAx $(printf -- '-e %s ' $ALLOWED_AXIOMS) "$out/axioms.txt" >"$out/unlisted-axioms.txt"
if [[ -s $out/unlisted-axioms.txt ]]; then failed+=(unlisted-axioms); fi

lake env lean scripts/end_walk.lean >"$out/endwalk.tsv" 2>"$out/endwalk.err"
record endwalk $?
python3 scripts/other_site_contracts.py >"$out/othersite.tsv" 2>"$out/othersite.err"
record othersite $?
python3 scripts/transfer_inventory.py --check >"$out/inventory.tsv" 2>"$out/inventory.err"
record inventory $?
python3 scripts/transfer_obligations.py >"$out/obligations.tsv" 2>"$out/obligations.err"
record obligations $?
grep -hE '^(BAD|RUN_MISMATCH|BAD_DECLARATION|STALE_KEY)' "$out"/{endwalk,othersite,inventory,obligations}.{tsv,err} \
  >"$out/contract-failures.txt"
if [[ -s $out/contract-failures.txt ]]; then failed+=(contracts); fi

python3 -I ../audit/check-imports.py HEAD --oleans .lake/build/lib/lean >"$out/imports.log" 2>&1
record imports $?
# Build outputs missing because TransferImports fails on `sorryAx` are the baseline; a new one blocks.
grep -h '^missing build output' "$out/imports.log" | sort >"$out/imports-missing.txt"
grep -h '^missing build output' "$prev/imports.log" | sort | comm -13 - "$out/imports-missing.txt" \
  >"$out/imports-new-missing.txt"
if [[ -s $out/imports-new-missing.txt ]]; then failed+=(imports); fi

ulimit -s 65536
echo "leanchecker-stack=64MiB" >>"$out/status"
: >"$out/leanchecker.log"
for module in $LEANCHECK; do
  echo "Checking $module..." >>"$out/leanchecker.log"
  if lake env leanchecker "$module" >>"$out/leanchecker.log" 2>&1; then
    echo "OK $module" >>"$out/leanchecker.log"
  else
    echo "FAIL $module" >>"$out/leanchecker.log"
    failed+=("leanchecker:$module")
  fi
done

[[ $(git rev-parse HEAD) == "$head" ]] || failed+=(head-changed)
{
  echo "lean-toolchain $(cat lean-toolchain)"
  echo "lean $(lake env lean --version)"
} >>"$out/status"
if [[ ${#failed[@]} == 0 ]]; then
  echo "PASS $head" | tee "$out/verdict"
  exit 0
fi
echo "FAIL $head: ${failed[*]}" | tee "$out/verdict"
exit 1
