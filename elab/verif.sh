#!/usr/bin/env bash
# verif.sh CORPUS OUT: score a verification corpus. CORPUS holds corpus.jsonl (declarations with a `project`),
# baseline.jsonl (stock Lean's instructions per declaration) and, per project P, P-env/export.ndjson,
# P-env/modules, P-env/meta and P-env/lean-path.txt (written by env.sh) and P/imports.txt (by corpus.sh). Builds as
# score.sh does and the meta layer's entry points (lean-meta, elab/META.md), then runs verif-run.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
"$here/build.sh"
(cd "$here/lean-meta" && lake build -q)
exec "$here/verif-run.sh" "$@"
