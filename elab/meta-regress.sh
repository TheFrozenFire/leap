#!/usr/bin/env bash
# The meta layer's regression sequences (meta-regress.txt): each line names a project and declarations, which one
# run of the elaborator built with lean-rt's `rc-check` elaborates in that order; each must elaborate. Then a file
# build of the module meta-regress/CompPoly.lean, which must stop where its header says. Usage:
# meta-regress.sh CORPUS OUT, with CORPUS a verification corpus as for verif.sh and the project snapshots in
# $SNAP (default ~/code/leap-scratch/snap).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
corpus=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
SNAP=${SNAP:-$s/snap}
(cd "$here" && cargo build --release -q --features lean-rt/rc-check --target-dir target/rc)
(cd "$here/lean-meta" && lake build -q)
fail=0
n=0
while read -r p decls; do
  [ -z "$p" ] && continue
  n=$((n + 1))
  d="$out/$n"
  mkdir -p "$d"
  python3 - "$corpus/corpus.jsonl" "$p" "$decls" "$d/corpus.jsonl" <<'EOF'
import json, sys
src, project, names, dst = sys.argv[1], sys.argv[2], sys.argv[3].split(), sys.argv[4]
lines = {}
for l in open(src):
    j = json.loads(l)
    if j['project'] == project:
        lines['.'.join(map(str, j['name']))] = l
open(dst, 'w').writelines(lines[n] for n in names)
EOF
  LEAP_LEAN_PATH="$(cat "$corpus/$p-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean" LEAP_LEAN_IMPORTS="$corpus/$p/imports.txt" \
    KERNEL_THREADS=${KERNEL_THREADS:-8} "$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS -E KERNEL_THREADS \
    "$here/target/rc/release/leap-elab" run "$SNAP/$p" "$d/corpus.jsonl" "$corpus/$p-env/export.ndjson" "$d" > "$d/run.log" 2>&1 || true
  ok=$(python3 -c 'import json, sys; print(sum(json.loads(l)["ok"] for l in open(sys.argv[1])))' "$d/elab.jsonl" 2>/dev/null || echo 0)
  total=$(echo "$decls" | wc -w)
  if [ "$ok" = "$total" ]; then echo "ok   $p $decls"; else echo "FAIL $p $decls ($ok of $total, $d/run.log)"; fail=1; fi
done < "$here/meta-regress.txt"
# The file-build case (meta-regress/CompPoly.lean in place of CompPoly's root module): `irreducible_def` (command 2)
# elaborates, its Mathlib `eqns` attribute running through the meta layer; `grind` (command 5) proves its goal with
# the `@[grind .]` theorem of command 4, whose record the meta layer's grind state takes up.
# `lift` and `congr!` synchronize metavariables across depths and local contexts (commands 6–7); the build stops at
# Instance synthesis for apply/rw retries after out-parameters resolve, array literal matches cover lengths and
# nested patterns with polymorphic and dependent targets, and failed rewrites restore implicit-variable errors.
# The build stops at command 24 because `extern`, an attribute Lean itself registers, is not supported rather than run interpreted.
d="$out/file"
mkdir -p "$d"
LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean" \
  "$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH \
  "$here/target/rc/release/leap-elab" build "$here/meta-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$d" CompPoly > "$d/run.log" 2>&1 || true
got=$(python3 -c 'import json, sys; j = json.loads(open(sys.argv[1]).readline()); print(j.get("command"), j.get("reason"))' "$d/status.jsonl" 2>/dev/null || echo none)
if [ "$got" = "24 attribute not supported: extern" ]; then echo "ok   file build: attributes, grind, metavariable synchronization, instance retries, array patterns, and failed rewrite rollback"; else echo "FAIL file build: $got ($d/run.log)"; fail=1; fi
exit $fail
