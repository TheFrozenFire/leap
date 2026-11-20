#!/usr/bin/env bash
# shared-write bench/remote/export-snapshots.sh: replace the four per-module exports, their stock metadata
# (TermElab.lean `meta`) and the elaborator snapshots built from both, from the pinned oleans.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
s=$HOME/code/leap-scratch
projects=(comppoly compstark aeneas mathlib)
modules() {
  if [[ $1 == mathlib ]]; then echo "$s/term-elab/mathlib-modules"; else echo "$s/verif-elab/$1-env/modules"; fi
}
metadata() {
  if [[ $1 == mathlib ]]; then echo "$s/term-elab/meta"; else echo "$s/verif-elab/$1-env/meta"; fi
}

if [[ ${1:-} == stage ]]; then
  out=$2
  shift 2
  bin=$PWD/elab/target/release/leap-elab
  exporter=$PWD/bench/term-elab/export
  cd "$exporter"
  lake build -q leapexport
  for p in "$@"; do
    dir=$out/$p
    mkdir "$dir"
    if [[ $p == mathlib ]]; then
      roots=(Mathlib)
      lp=$(cat "$s/pgo/mathlib-lean-path.txt")
    else
      mapfile -t roots < "$s/verif-elab/$p/imports.txt"
      lp=$(cat "$s/verif-elab/$p-env/lean-path.txt")
    fi
    echo "Exporting $p from ${#roots[@]} roots"
    LEAN_PATH="$lp" LEAN_NUM_THREADS=2 "$exporter/.lake/build/bin/leapexport" "--modules=$dir/modules" "${roots[@]}"
    # The stock metadata, by this checkout's TermElab.lean with the exporter's pinned Lean.
    LEAN_PATH="$lp" lean --run "$(dirname "$exporter")/TermElab.lean" meta "$dir/meta" "${roots[@]}"
    python3 "$here/export-format.py" meta HEAD > "$dir/meta/export-format"
    cmp "$dir/meta/modules.txt" "$dir/modules/modules.txt"
    cmp "$(modules "$p")/imports.txt" "$dir/modules/imports.txt"
    "$bin" build-env "$dir/modules" "$dir/meta" "$dir/snap"
  done
  exit 0
fi

[[ ${REMOTE_SHARED_WRITER:-} == 1 ]] || { echo "run under bench/remote/shared-write" >&2; exit 1; }
case $# in
  0)
    stage=$(mktemp -d "$s/export-snapshots.XXXXXXXX")
    trap 'rm -rf -- "$stage"' EXIT
    REMOTE_TYPE=xlarge "$here/remote-run" bash -euc 'mkdir -p "$2"; exec bash "$1" stage "$2" "${@:3}"' _ "$here/export-snapshots.sh" "$stage" "${projects[@]}"
    ;;
  2)
    # Exchange leaves the displaced generation in the staging directory for rollback.
    [[ $1 == exchange ]] || exit 2
    stage=$2
    ;;
  *) exit 2 ;;
esac
git fetch -q origin
schema=$(python3 "$here/snap-schema.py" rev origin/main)
format=$(python3 "$here/export-format.py" rev HEAD)
pairs=()
for p in "${projects[@]}"; do
  cmp <(printf '%s\n' "${format%%/*}") "$stage/$p/modules/export-format"
  cmp <(printf '%s\n' "${format#*/}") "$stage/$p/meta/export-format"
  cmp "$(metadata "$p")/modules.txt" "$stage/$p/meta/modules.txt"
  cmp "$stage/$p/modules/export-format" "$stage/$p/snap/export-format"
  cmp "$(modules "$p")/modules.txt" "$stage/$p/modules/modules.txt"
  cmp "$(modules "$p")/imports.txt" "$stage/$p/modules/imports.txt"
  cmp "$stage/$p/modules/modules.txt" "$stage/$p/snap/modules.txt"
  cmp "$stage/$p/modules/imports.txt" "$stage/$p/snap/imports.txt"
  pairs+=("$stage/$p/modules" "$(modules "$p")" "$stage/$p/meta" "$(metadata "$p")" "$stage/$p/snap" "$s/snap/$p")
done
python3 - "$schema" "${pairs[@]}" <<'PY'
import ctypes
import os
import sys
from pathlib import Path
from struct import unpack

schema = int(sys.argv[1], 16)
pairs = list(zip(sys.argv[2::2], sys.argv[3::2], strict=True))
for incoming, _ in pairs:
    directory = Path(incoming)
    if directory.name == "modules":
        count = len((directory / "modules.txt").read_text().splitlines())
        for i in range(count):
            if not (directory / f"{i}.bin").is_file():
                raise SystemExit(f"{directory}: missing module {i}")
    elif directory.name == "meta":
        count = len((directory / "modules.txt").read_text().splitlines())
        for f in ["head.jsonl"] + [f"{i}.jsonl" for i in range(count)]:
            if not (directory / f).is_file():
                raise SystemExit(f"{directory}: missing {f}")
    else:
        stamp, = unpack("<Q", (directory / "stamp.bin").read_bytes())
        for file in ("elab.bin", "simp.bin"):
            with (directory / file).open("rb") as stream:
                if unpack("<QQ", stream.read(16)) != (stamp, schema):
                    raise SystemExit(f"{directory}/{file}: snapshot stamp or main schema differs")

libc = ctypes.CDLL(None, use_errno=True)
def exchange(a, b):
    if libc.renameat2(-100, os.fsencode(a), -100, os.fsencode(b), 2) != 0:
        raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()), a, b)
swapped = []
try:
    for a, b in pairs:
        exchange(a, b)
        swapped.append((a, b))
except BaseException:
    for a, b in reversed(swapped):
        exchange(a, b)
    raise
PY
