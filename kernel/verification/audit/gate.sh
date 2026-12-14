#!/usr/bin/env bash
# Gate one checked-out integration round with stock Lean on a Boat proof VM. Usage: gate.sh OUT PREV
#
# PREV is the previous round's OUT: its `status` names its HEAD and open count, and its `open-names.txt`,
# `axioms.txt`, `warnings.txt`, `sorry.txt`, `imports.log`, `inventory.tsv`, and `unused-variables.txt`,
# `discarded-bindings.txt` and `premises.txt` (each headed by that HEAD) are the baseline. OUT receives the logs,
# `status` (an `-exit=` and a `-time=` line per step, or a `=not-run:` line with the reason), the review files
# `open-added.txt`, `open-removed.txt`, `sorry-new.txt`, `warnings-new.txt`, `binders-new.txt`,
# `binders-required.txt`, `unused-variables-new.txt`, `discarded-bindings-new.txt`, `premises-new.txt` and
# `unreached-proofs-new.txt`, and `verdict`. The checks before the build are
# prebuild.sh's, as in run.sh. A round's build is complete except for TransferImports, which fails with the count of
# theorems that reach `sorryAx`; every other step must end with its recognised outcome. The exit status is 0 only when
# every check passes, and `verdict` names each failed check.
set -uo pipefail
export LC_ALL=C

[[ $# == 2 && -n $1 && -n $2 ]] || exit 2
mkdir -p "$1/build" || exit 2
out=$(realpath "$1") || exit 2
prev=$(realpath -e "$2") || exit 2
[[ $out != "$prev" ]] || exit 2
SITES="unused-variables discarded-bindings premises"
for file in open-names.txt axioms.txt warnings.txt sorry.txt imports.log inventory.tsv; do [[ -f $prev/$file ]] || exit 2; done
prev_head=$(sed -n 's/^HEAD //p' "$prev/status")
prev_count=$(sed -n 's/^open-count=//p' "$prev/status")
[[ $prev_head =~ ^[0-9a-f]{40}$ && $prev_count =~ ^[0-9]+$ && $prev_count == $(wc -l <"$prev/open-names.txt") ]] ||
  exit 2
for list in $SITES; do [[ -f $prev/$list.txt && $(head -n 1 "$prev/$list.txt") == "HEAD $prev_head" ]] || exit 2; done
root=$(git rev-parse --show-toplevel) || exit 2
cd "$root/kernel/verification/refinement" || exit 2
rm -f -- "$out/verdict" "$out/status" || exit 2
head=$(git rev-parse HEAD) || exit 2
{
  echo "HEAD $head"
  echo "PREV $prev_head"
} >"$out/status"

failed=()
record() { echo "$1-exit=$2" >>"$out/status"; }
timed() {
  local name=$1
  shift
  /usr/bin/time -a -o "$out/status" -f "$name-time=%e s, peak %M KiB" "$@"
}
clean() { [[ -z $(git status --porcelain --untracked-files=no) ]] || failed+=("dirty-tree-$1"); }
COUNT='^(error|info): audit/ReleaseAudit/TransferImports\.lean:[0-9]+:[0-9]+: [0-9]+ refinement theorems reach sorryAx\.$'
BOUNDARY='Checked [1-9][0-9]* refinement theorems against the library axiom boundary\.'
# Each release-audit root reports its registered exports once per build, with the reviewed number, and one axiom
# report for each export: as many reports as exports, each under a different name.
EXPORTS="Statement:1 DagStatement:1 Claims:5"
# The modules the build never produces.
NOT_BUILT="Kernel.FunsExternal_Template Kernel.TypesExternal_Template"
# While refinement theorems reach `sorryAx`, TransferImports rejects with a positive count, so neither it nor the root
# module that imports it has current build output to replay. Only that rejection exempts exactly these two modules,
# and each only while the import report lists its build output as missing.
REJECTED="ReleaseAudit.TransferImports ReleaseAudit"
REJECTION='^error: audit/ReleaseAudit/TransferImports\.lean:[0-9]+:[0-9]+: [1-9][0-9]* refinement theorems reach sorryAx\.$'
EXTRA="Layered ReleaseAudit.Claims ReleaseAudit.Statement ReleaseAudit.DagStatement ReleaseAudit.TransferImports TransferProofs
  Layered.Stateful.DagSim Layered.Stateful.PureSim Layered.Host.PureM6 Layered.Stateful.KernelSound"

clean before
message=$(timed prebuild bash ../audit/prebuild.sh "$out/build")
status=$?
record prebuild "$status"
if [[ $status != 0 ]]; then
  echo "$message" >"$out/prebuild-failure.txt"
  failed+=(prebuild)
fi

# A build passes when it reports TransferImports' count exactly once and both release-audit checks, its only errors
# are a nonzero count and Lake's summary, and it exits 0 with a zero count or 1 with a nonzero one.
build() {
  local name=$1
  shift
  timed "$name" lake build "$@" >"$out/$name.log" 2>&1
  local status=$?
  record "$name" "$status"
  grep '^error' "$out/$name.log" | grep -vE -e "${COUNT/(error|info)/error}" -e '^error: build failed$' \
    >"$out/$name-errors.txt"
  local counts
  counts=$(grep -cE "$COUNT" "$out/$name.log")
  if [[ -s $out/$name-errors.txt ]]; then
    failed+=("$name-errors")
  elif [[ $counts != 1 ]]; then
    failed+=("$name-count")
  elif ! { { [[ $status == 0 ]] && grep -qE "${COUNT/(error|info)/info}" "$out/$name.log"; } ||
    { [[ $status == 1 ]] && grep -qE "${COUNT/(error|info)/error}" "$out/$name.log"; }; }; then
    failed+=("$name")
  fi
  grep -qE "$BOUNDARY" "$out/$name.log" || failed+=("$name-audit-lines")
  local root reports
  for root in $EXPORTS; do
    [[ $(grep -cE "^info: audit/ReleaseAudit/${root%%:*}\.lean:[0-9]+:[0-9]+: Checked the semantic contracts of ${root#*:} registered exports\.$" "$out/$name.log") == 1 ]] ||
      failed+=("$name-exports:${root%%:*}")
    reports=$(grep -oE "^info: audit/ReleaseAudit/${root%%:*}\.lean:[0-9]+:[0-9]+: axioms [^ :]+: \[" "$out/$name.log" |
      sed -E 's/.*: axioms ([^ :]+): \[$/\1/')
    [[ $(printf '%s' "$reports" | grep -c .) == "${root#*:}" && $(printf '%s\n' "$reports" | sort -u | grep -c .) == "${root#*:}" ]] ||
      failed+=("$name-export-axioms:${root%%:*}")
  done
}
build default
# shellcheck disable=SC2086
build extra $EXTRA

bash ../audit/gate-baseline.sh "$out" 2>"$out/baseline.err"
record baseline $?
count=$(sort -u "$out/open-counts.txt")
if [[ $(wc -l <"$out/open-counts.txt") == 2 && $count =~ ^[0-9]+$ && $count == $(wc -l <"$out/open-names.txt") ]] &&
  cmp -s "$out/open-names.txt" "$out/open-names-extra.txt"; then
  echo "open-count=$count" >>"$out/status"
else
  failed+=(open-names)
fi
sort -u "$prev/open-names.txt" | comm -13 - "$out/open-names.txt" >"$out/open-added.txt"
sort -u "$prev/open-names.txt" | comm -23 - "$out/open-names.txt" >"$out/open-removed.txt"

[[ -s $out/axioms.txt ]] || failed+=(axioms)
# An axiom outside the previous round's parsed set blocks until it is reviewed.
sort -u "$prev/axioms.txt" | comm -13 - "$out/axioms.txt" >"$out/axioms-new.txt"
if [[ -s $out/axioms-new.txt ]]; then failed+=(axioms-new); fi

# Warnings by file and message. A new one in a release-audit or statement file blocks, except the unused-variable
# warning of a required binder (required-binders.tsv), which the binder lists count; new `sorry` declarations and the
# other new warnings are listed for review.
sort -u "$prev/warnings.txt" | comm -13 - "$out/warnings.txt" >"$out/warnings-new.txt"
statement_files=$(tail -n +2 ../audit/statement-files.tsv | cut -f1 | sort -u)
{
  grep -E '^audit/' "$out/warnings-new.txt"
  grep -F -f <(printf '%s: \n' $statement_files) "$out/warnings-new.txt"
} | grep -vxF -f <(tail -n +2 ../audit/required-binders.tsv | cut -f1,3 |
  sed -E 's/^([^\t]*)\t(.*)$/\1: Variable name `\2` is not explicitly referenced./') >"$out/warnings-blocking.txt"
if [[ -s $out/warnings-blocking.txt ]]; then failed+=(warnings); fi
# Every `sorry` declaration of a file that has more of them than in the previous round.
python3 -I -c '
import collections, sys
count = lambda path: collections.Counter(l.rsplit(":", 1)[0] for l in open(path).read().split())
old, new = count(sys.argv[1]), count(sys.argv[2])
grown = {f for f in new if new[f] > old[f]}
print("\n".join(l for l in open(sys.argv[2]).read().split() if l.rsplit(":", 1)[0] in grown))
' "$prev/sorry.txt" "$out/sorry.txt" | grep . >"$out/sorry-new.txt"
echo "warnings=$(wc -l <"$out/warnings.txt") new=$(wc -l <"$out/warnings-new.txt")" >>"$out/status"
# Unused variables, discarded bindings and direct-rule premises, counted by file, declaration and name: a new unused
# variable or discarded binding blocks, and new premises are listed (gate-reports.py).
for list in $SITES; do
  python3 -I ../audit/gate-reports.py "$list" "$out" "$prev" >"$out/$list-check.txt" || failed+=("$list")
  echo "$list=$(tail -n +2 "$out/$list.txt" | wc -l) new=$(wc -l <"$out/$list-new.txt")" >>"$out/status"
done
# Underscore premises in declaration headers added since the previous round.
git diff -U0 "$prev_head" HEAD -- '*.lean' |
  grep -E '^(\+\+\+ |\+.*\(_[A-Za-z0-9_]* *:)' | grep -B1 -E '^\+[^+]' | grep -v '^--$' >"$out/binders-new.txt"

timed fixtures lake env python3 ../audit/fixtures/check.py "$out/build/fixtures" >"$out/fixtures.log" 2>&1
status=$?
record fixtures "$status"
[[ $status == 0 ]] || failed+=(fixtures)
echo "premises=not-run: premises.py reads a complete build's contracts, and the round's TransferImports fails" \
  >>"$out/status"

# A report passes with an allowed exit status, its marker row and nothing on stderr.
report() {
  local name=$1 allowed=$2 marker=$3
  shift 3
  timed "$name" "$@" >"$out/$name.tsv" 2>"$out/$name.err"
  local status=$?
  record "$name" "$status"
  [[ " $allowed " == *" $status "* ]] && grep -qE "$marker" "$out/$name.tsv" && ! [[ -s $out/$name.err ]] ||
    failed+=("$name")
}
report endwalk 0 $'^UNREACHED_SORRIES\t' lake env lean scripts/end_walk.lean
report othersite 0 $'^SUMMARY\tstatements_by_source\t' python3 scripts/other_site_contracts.py
# The inventory check's exit must be the one its report gives (gate-reports.py).
timed inventory python3 scripts/transfer_inventory.py --check >"$out/inventory.tsv" 2>"$out/inventory.err"
record inventory $?
python3 -I ../audit/gate-reports.py inventory "$out" "$prev" >"$out/inventory-check.txt" || failed+=(inventory)
report obligations 0 $'^SUMMARY\tsources_with_unresolved_shapes\t' python3 scripts/transfer_obligations.py
grep -hE '^(BAD|RUN_MISMATCH|BAD_DECLARATION|STALE_KEY)' "$out"/{endwalk,othersite,inventory,obligations}.tsv \
  >"$out/contract-failures.txt"
if [[ -s $out/contract-failures.txt ]]; then failed+=(contracts); fi

timed imports python3 -I ../audit/check-imports.py HEAD --oleans .lake/build/lib/lean >"$out/imports.log" 2>&1
status=$?
record imports "$status"
python3 -I ../audit/gate-reports.py imports "$out" "$prev" >"$out/imports-check.txt" || failed+=(imports)

# Replay every built Lean module changed since the previous round, and the release-audit roots, each by its exact
# name with stock replayFromImports (replay.lean), after its controls.
lake env python3 -I ../audit/fixtures/replay.py >"$out/replay-control.log" 2>&1
status=$?
record replay-control "$status"
[[ $status == 0 ]] || failed+=(replay-control)
git diff --name-only "$prev_head" HEAD -- . >"$out/changed.txt" || failed+=(changed-files)
modules=$(python3 -I -c '
import posixpath, sys, tomllib
libs = tomllib.load(open("lakefile.toml", "rb"))["lean_lib"]
names = {"ReleaseAudit.Statement", "ReleaseAudit.DagStatement", "ReleaseAudit.Claims"}
for line in open(sys.argv[1]):
    path = posixpath.relpath(line.strip(), "kernel/verification/refinement")
    for lib in libs:
        rel = posixpath.relpath(path, lib.get("srcDir", "."))
        if path.endswith(".lean") and posixpath.exists(path) and (
                rel == lib["name"] + ".lean" or rel.startswith(lib["name"] + "/")):
            names.add(rel[:-5].replace("/", "."))
print("\n".join(sorted(names)))' "$out/changed.txt") || failed+=(replay-list)
ulimit -s 65536
echo "replay-stack=64MiB" >>"$out/status"
for module in $modules; do
  [[ " $NOT_BUILT " == *" $module "* ]] && continue
  if [[ " $REJECTED " == *" $module "* ]] && grep -Eq "$REJECTION" "$out/default.log" &&
    grep -Fxq "missing build output: $module" "$out/imports.log"; then
    echo "replay-skipped $module: TransferImports rejects" >>"$out/status"
    continue
  fi
  log="$out/replay/$module.log"
  mkdir -p "$out/replay"
  timed "replay:$module" env REPLAY_MODULE="$module" lake env lean ../audit/replay.lean >"$log" 2>&1
  status=$?
  if [[ $status == 0 && $(tail -n 1 "$log") == "replayed $module" && $(grep -Fxc "replayed $module" "$log") == 1 ]]; then
    echo "replay-ok $module" >>"$out/status"
  else
    failed+=("replay:$module")
  fi
done
grep -h '^leanchecker-olean ' "$out"/replay/*.log 2>/dev/null | sort -u >>"$out/status"

[[ $(git rev-parse HEAD) == "$head" ]] || failed+=(head-changed)
# The recorded results at verdict time: each step exactly once with a recognised exit, and the stamp check's message.
for expected in prebuild:0 default:0,1 extra:0,1 baseline:0 replay-control:0 fixtures:0 endwalk:0 othersite:0 inventory:0,1 obligations:0 \
  imports:0,1; do
  step=${expected%%:*}
  lines=$(grep -E "^$step-exit=" "$out/status")
  [[ $(grep -c . <<<"$lines") == 1 && ",${expected#*:}," == *",${lines#*=},"* ]] || failed+=("status:$step")
done
[[ $(cat "$out/build/closure-stamp.log" 2>/dev/null) == "closure stamp current" ]] || failed+=(stamp)
for kind in imports inventory; do
  python3 -I ../audit/gate-reports.py "$kind" "$out" "$prev" >"$out/$kind-verdict-check.txt" || failed+=("verdict:$kind")
done
clean after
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
