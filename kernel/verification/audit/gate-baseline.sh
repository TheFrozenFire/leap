#!/usr/bin/env bash
# Derive a gated round's comparison files from its build logs. Usage: gate-baseline.sh DIR
#
# Reads DIR/default.log and DIR/extra.log, as gate.sh writes them, and the HEAD line of DIR/status, and writes
# DIR/open-names.txt and DIR/open-names-extra.txt (the theorems each log reports as reaching `sorryAx`),
# DIR/open-counts.txt (the counts TransferImports reports), DIR/axioms.txt (every axiom of every `depends on axioms`
# report), DIR/warnings.txt (each Lean warning by file and message), DIR/sorry.txt (file and line of each `sorry`
# declaration), and binder-sites.py's lists DIR/unused-variables.txt (the unused-variable warnings of both logs),
# DIR/discarded-bindings.txt and DIR/premises.txt (the discarded bindings and direct-rule premises of the sources at
# HEAD). gate.sh uses it for the round it gates, and for a previous round gated without it.
set -uo pipefail
export LC_ALL=C
[[ $# == 1 && -f $1/default.log && -f $1/extra.log ]] || exit 2
dir=$1
head=$(sed -n 's/^HEAD //p' "$dir/status")
[[ $head =~ ^[0-9a-f]{40}$ ]] || exit 2
audit=$(dirname "$(realpath "$0")")
COUNT='^(error|info): audit/ReleaseAudit/TransferImports\.lean:[0-9]+:[0-9]+: [0-9]+ refinement theorems reach sorryAx\.$'
WARNING='^warning: ([^: ]+\.lean):([0-9]+):[0-9]+: '
open_names() { sed -nE 's/^info: [^ ]+: (.*) reaches sorryAx$/\1/p' "$1" | sort -u; }
open_names "$dir/default.log" >"$dir/open-names.txt"
open_names "$dir/extra.log" >"$dir/open-names-extra.txt"
grep -hE "$COUNT" "$dir/default.log" "$dir/extra.log" | sed -E 's/.*: ([0-9]+) refinement .*/\1/' >"$dir/open-counts.txt"
python3 -I "$audit/axiom-sets.py" "$dir/default.log" "$dir/extra.log" >"$dir/axioms.txt" || exit 1
grep -hE "$WARNING" "$dir/default.log" | sed -E "s#$WARNING#\1: #" | sort -u >"$dir/warnings.txt"
grep -hE "$WARNING"'declaration uses .sorry.$' "$dir/default.log" | sed -E "s#$WARNING.*#\1:\2#" | sort -u \
  >"$dir/sorry.txt"
status=0
python3 -I "$audit/binder-sites.py" unused "$head" "$dir/default.log" "$dir/extra.log" >"$dir/unused-variables.txt" ||
  status=1
python3 -I "$audit/binder-sites.py" discarded "$head" >"$dir/discarded-bindings.txt" || status=1
python3 -I "$audit/binder-sites.py" premises "$head" >"$dir/premises.txt" || status=1
exit $status
