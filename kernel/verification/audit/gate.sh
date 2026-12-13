#!/usr/bin/env bash
# Gate one checked-out integration round with stock Lean on a Boat proof VM. Usage: gate.sh OUT PREV
#
# PREV is the previous round's OUT: its `status` names its HEAD and open count, and its `open-names.txt`,
# `axioms.txt`, `warnings.txt` and `sorry.txt` are the baseline. OUT receives the logs, `status` (an `-exit=` and a `-time=` line
# per step, or a `=not-run:` line with the reason), the review files `open-added.txt`, `open-removed.txt`,
# `sorry-new.txt`, `warnings-new.txt` and `binders-new.txt`, and `verdict`. The checks before the build are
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
for file in open-names.txt axioms.txt warnings.txt sorry.txt; do [[ -f $prev/$file ]] || exit 2; done
prev_head=$(sed -n 's/^HEAD //p' "$prev/status")
prev_count=$(sed -n 's/^open-count=//p' "$prev/status")
[[ $prev_head =~ ^[0-9a-f]{40}$ && $prev_count =~ ^[0-9]+$ && $prev_count == $(wc -l <"$prev/open-names.txt") ]] ||
  exit 2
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
EXPORTS='Checked the semantic contracts of [1-9][0-9]* registered exports\.'
WARNING='^warning: ((audit|layered|models|src|generated)/[^:]+):([0-9]+):[0-9]+: '
# The build outputs TransferImports' failure leaves missing, and the modules the build never produces.
MISSING_BASELINE=$'missing build output: ReleaseAudit\nmissing build output: ReleaseAudit.TransferImports'
NOT_BUILT="Kernel.FunsExternal_Template Kernel.TypesExternal_Template"
EXTRA="Layered ReleaseAudit.Claims ReleaseAudit.Statement ReleaseAudit.TransferImports TransferProofs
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
  grep -qE "$BOUNDARY" "$out/$name.log" && grep -qE "$EXPORTS" "$out/$name.log" || failed+=("$name-audit-lines")
}
build default
# shellcheck disable=SC2086
build extra $EXTRA

open_names() { { grep -E '^info: [^ ]+: .* reaches sorryAx$' "$1" || true; } | sed -E 's/^info: [^ ]+: (.*) reaches sorryAx$/\1/' |
  sort -u; }
open_names "$out/default.log" >"$out/open-names.txt"
counts=$(grep -hE "$COUNT" "$out/default.log" "$out/extra.log" | grep -oE '[0-9]+ refinement' | cut -d' ' -f1 | sort -u)
if [[ $counts =~ ^[0-9]+$ && $counts == $(wc -l <"$out/open-names.txt") ]] &&
  open_names "$out/extra.log" | cmp -s - "$out/open-names.txt"; then
  echo "open-count=$counts" >>"$out/status"
else
  failed+=(open-names)
fi
sort -u "$prev/open-names.txt" | comm -13 - "$out/open-names.txt" >"$out/open-added.txt"
sort -u "$prev/open-names.txt" | comm -23 - "$out/open-names.txt" >"$out/open-removed.txt"

python3 -I ../audit/axiom-sets.py "$out/default.log" "$out/extra.log" >"$out/axioms.txt" 2>"$out/axioms.err"
status=$?
record axioms "$status"
[[ $status == 0 && -s $out/axioms.txt ]] || failed+=(axioms)
# An axiom outside the previous round's parsed set blocks until it is reviewed.
sort -u "$prev/axioms.txt" | comm -13 - "$out/axioms.txt" >"$out/axioms-new.txt"
if [[ -s $out/axioms-new.txt ]]; then failed+=(axioms-new); fi

# Warnings by file and message. A new one in a release-audit or statement file, or any unused variable, blocks; new
# `sorry` declarations and the other new warnings are listed for review.
grep -hE "$WARNING" "$out/default.log" | sed -E "s#$WARNING#\1: #" | sort -u >"$out/warnings.txt"
sort -u "$prev/warnings.txt" | comm -13 - "$out/warnings.txt" >"$out/warnings-new.txt"
statement_files=$(tail -n +2 ../audit/statement-files.tsv | cut -f1 | sort -u)
grep -E '^audit/' "$out/warnings-new.txt" >"$out/warnings-blocking.txt"
grep -F -f <(printf '%s: \n' $statement_files) "$out/warnings-new.txt" >>"$out/warnings-blocking.txt"
grep -E ': unused variable ' "$out/warnings.txt" >>"$out/warnings-blocking.txt"
if [[ -s $out/warnings-blocking.txt ]]; then failed+=(warnings); fi
grep -hE "$WARNING"'declaration uses .sorry.$' "$out/default.log" | sed -E "s#$WARNING.*#\1:\3#" | sort -u >"$out/sorry.txt"
# Every `sorry` declaration of a file that has more of them than in the previous round.
python3 -I -c '
import collections, sys
count = lambda path: collections.Counter(l.rsplit(":", 1)[0] for l in open(path).read().split())
old, new = count(sys.argv[1]), count(sys.argv[2])
grown = {f for f in new if new[f] > old[f]}
print("\n".join(l for l in open(sys.argv[2]).read().split() if l.rsplit(":", 1)[0] in grown))
' "$prev/sorry.txt" "$out/sorry.txt" | grep . >"$out/sorry-new.txt"
echo "warnings=$(wc -l <"$out/warnings.txt") new=$(wc -l <"$out/warnings-new.txt")" >>"$out/status"
# Underscore premises in declaration headers and discarded `let _ :=` bindings added since the previous round.
git diff -U0 "$prev_head" HEAD -- '*.lean' |
  grep -E '^(\+\+\+ |\+.*(\(_[A-Za-z0-9_]* *:|let _ :=))' | grep -B1 -E '^\+[^+]' | grep -v '^--$' >"$out/binders-new.txt"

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
# The inventory check exits 1 while transfer sources remain open; its summary rows count them.
report inventory "0 1" $'^SUMMARY\ttransfer_sources\t' python3 scripts/transfer_inventory.py --check
report obligations 0 $'^SUMMARY\tsources_with_unresolved_shapes\t' python3 scripts/transfer_obligations.py
grep -hE '^(BAD|RUN_MISMATCH|BAD_DECLARATION|STALE_KEY)' "$out"/{endwalk,othersite,inventory,obligations}.tsv \
  >"$out/contract-failures.txt"
if [[ -s $out/contract-failures.txt ]]; then failed+=(contracts); fi

timed imports python3 -I ../audit/check-imports.py HEAD --oleans .lake/build/lib/lean >"$out/imports.log" 2>&1
status=$?
record imports "$status"
grep -vE "^[0-9]+ project modules, [0-9]+ reached from Lake's default targets, [0-9]+ exclusions$|^Proof import coverage failed$" \
  "$out/imports.log" >"$out/imports-problems.txt"
if ! grep -qE "^[0-9]+ project modules, " "$out/imports.log" ||
  ! { { [[ $status == 0 ]] && ! [[ -s $out/imports-problems.txt ]]; } ||
    { [[ $status == 1 ]] && [[ $(cat "$out/imports-problems.txt") == "$MISSING_BASELINE" ]]; }; }; then
  failed+=(imports)
fi

# Replay every built Lean module changed since the previous round, and the release-audit roots, with stock leanchecker.
git diff --name-only "$prev_head" HEAD -- . >"$out/changed.txt" || failed+=(changed-files)
modules=$(python3 -I -c '
import posixpath, sys, tomllib
libs = tomllib.load(open("lakefile.toml", "rb"))["lean_lib"]
names = {"ReleaseAudit.Statement", "ReleaseAudit.Claims"}
for line in open(sys.argv[1]):
    path = posixpath.relpath(line.strip(), "kernel/verification/refinement")
    for lib in libs:
        rel = posixpath.relpath(path, lib.get("srcDir", "."))
        if path.endswith(".lean") and posixpath.exists(path) and (
                rel == lib["name"] + ".lean" or rel.startswith(lib["name"] + "/")):
            names.add(rel[:-5].replace("/", "."))
print("\n".join(sorted(names)))' "$out/changed.txt") || failed+=(leanchecker-list)
ulimit -s 65536
echo "leanchecker-stack=64MiB" >>"$out/status"
: >"$out/leanchecker.log"
for module in $modules; do
  [[ " $NOT_BUILT " == *" $module "* ]] && continue
  echo "Checking $module..." >>"$out/leanchecker.log"
  if timed "leanchecker:$module" lake env leanchecker "$module" >>"$out/leanchecker.log" 2>&1; then
    echo "OK $module" >>"$out/leanchecker.log"
  else
    echo "FAIL $module" >>"$out/leanchecker.log"
    failed+=("leanchecker:$module")
  fi
done

[[ $(git rev-parse HEAD) == "$head" ]] || failed+=(head-changed)
# The recorded results at verdict time: each step exactly once with a recognised exit, and the stamp check's message.
for expected in prebuild:0 default:0,1 extra:0,1 axioms:0 fixtures:0 endwalk:0 othersite:0 inventory:0,1 obligations:0 \
  imports:0,1; do
  step=${expected%%:*}
  lines=$(grep -E "^$step-exit=" "$out/status")
  [[ $(grep -c . <<<"$lines") == 1 && ",${expected#*:}," == *",${lines#*=},"* ]] || failed+=("status:$step")
done
[[ $(cat "$out/build/closure-stamp.log" 2>/dev/null) == "closure stamp current" ]] || failed+=(stamp)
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
