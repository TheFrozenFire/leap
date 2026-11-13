#!/usr/bin/env bash
# The meta layer's regression sequences (meta-regress.txt): each line names a project and declarations, which one
# run of the elaborator built with lean-rt's `rc-check` elaborates in that order; each must elaborate. Then a file
# build of the modules in meta-regress, which must stop where CompPoly.lean's header says. Usage:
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
    KERNEL_THREADS=${KERNEL_THREADS:-8} "$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS -E KERNEL_THREADS \
    "$here/target/rc/release/leap-elab" run "$SNAP/$p" "$d/corpus.jsonl" "$corpus/$p-env/export.ndjson" "$d" > "$d/run.log" 2>&1 || true
  ok=$(python3 -c 'import json, sys; print(sum(json.loads(l)["ok"] for l in open(sys.argv[1])))' "$d/elab.jsonl" 2>/dev/null || echo 0)
  total=$(echo "$decls" | wc -w)
  if [ "$ok" = "$total" ]; then echo "ok   $p $decls"; else echo "FAIL $p $decls ($ok of $total, $d/run.log)"; fail=1; fi
done < "$here/meta-regress.txt"
# The file-build case (meta-regress/CompPoly.lean in place of CompPoly's root module): `irreducible_def` (command 2)
# elaborates, its Mathlib `eqns` attribute running through the meta layer; `grind` (command 5) proves its goal with
# the `@[grind .]` theorem of command 4, whose record the meta layer's grind state takes up.
# `lift` and `congr!` synchronize metavariables across depths and local contexts (commands 6–7).
# Instance synthesis for apply/rw retries after out-parameters resolve, array literal matches cover lengths and
# nested patterns with polymorphic and dependent targets, and failed rewrites restore implicit-variable errors.
# The imported fixture uses private grind annotations internally; command 24 uses its public registration.
# Grind canonicalizes a project instance and its alias through native symbolic instance search (commands 25–30).
# `@[extern]` (command 31) carries no record; grind identifies an equation lemma's instance with the goal's term (command 33).
d="$out/file"
mkdir -p "$d"
LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean" \
  "$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH \
  "$here/target/rc/release/leap-elab" build "$here/meta-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$d" CompPoly > "$d/run.log" 2>&1 || true
if python3 - "$d/status.jsonl" <<'EOF'
import json, sys
from pathlib import Path
rows = [json.loads(l) for l in open(sys.argv[1])]
assert len(rows) == 2, rows
records, root = rows
assert records['module'] == 'CompPoly.Data.Option.Lemmas' and records['status'] == 'built', records
assert not records['onStandIns'], records
assert root['module'] == 'CompPoly' and root['status'] == 'built', root
assert not root['onStandIns'], root
metadata = Path(sys.argv[1]).parent / 'CompPoly.Data.Option.Lemmas.jsonl'
private = [j for j in map(json.loads, metadata.read_text().splitlines())
           if j.get('proof', [])[-1:] == ['privateValue_eq']]
assert any('simp' in j for j in private) and any('grind' in j for j in private), private
EOF
then echo "ok   file build: dependency attributes, local and imported grind records, private record visibility, native project instances in grind, lift/congr metavariables, instance retries, array patterns, rewrite rollback, extern attribute, grind term sharing"; else echo "FAIL file build ($d/run.log)"; fail=1; fi
exit $fail
