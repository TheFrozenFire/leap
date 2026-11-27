#!/usr/bin/env bash
# leap-refresh.sh OUT PREVIOUS: leap's complete toolchain set (deps/leap) for this checkout, inside a remote-run job.
# PREVIOUS is a complete toolchain set (Lean core, then LeapMeta) and its producer-revision a revision whose leap-elab
# runs on it: its LeapMeta.lean is PREVIOUS's (the runtime's pairing check, `Leap.sourceText`) and its loader reads
# complete sets. Builds
# PRODUCER's leap-elab in a worktree of its own under /tmp and its native library for PREVIOUS; with it, on PREVIOUS
# (LEAP_TOOLCHAIN), this checkout's LeapMeta over PREVIOUS's Lean core (dependencies.py's leapmeta part, --producer);
# then this checkout's leap-elab builds its native library from the new set, the pairing a later refresh relies on. OUT
# gets the part's directory (OUT/leapmeta: set, summary.json, statuses), OUT/native.log, and the set's tags:
# leapmeta-key (the digest of LeapMeta's sources the runtime checks), leapmeta-revision and producer-revision (both this checkout's
# HEAD: its leap-elab runs on the set, the next refresh's producer), written before that check. Exits nonzero when a step fails or a LeapMeta module is not
# compatible; bench/remote/leap-publish.sh publishes OUT/leapmeta/set as deps/leap.
set -euo pipefail
out=$1 previous=$2
producer=$(cat "$previous/producer-revision")
tree=$(git rev-parse --show-toplevel) p=/tmp/leap-producer
mkdir -p "$out"
# PREVIOUS's Lean core: the set without its LeapMeta modules, over PREVIOUS's store.
core=/tmp/leap-refresh-core
rm -rf "$core"; mkdir -p "$core"
grep -v '^LeapMeta' "$previous/modules.txt" > "$core/modules.txt"
for f in format head.jsonl builtin-parser.jsonl; do cp "$previous/$f" "$core/"; done
ln -s "$previous/artifacts" "$core/artifacts"
# The producer: its own worktree and target directory, kept across refreshes on the VM.
git -C "$tree" worktree remove --force "$p" 2> /dev/null || true
git -C "$tree" worktree add --detach "$p" "$producer"
(cd "$p/elab" && CARGO_TARGET_DIR=/tmp/leap-producer-target cargo build --release && (cd lean-meta && lake build) \
  && LEAP_TOOLCHAIN=$previous ./native.sh /tmp/leap-producer-target/release/leap-elab) > "$out/producer.log" 2>&1
LEAP_TOOLCHAIN=$previous python3 -B "$tree/bench/file-build/dependencies.py" --producer /tmp/leap-producer-target/release/leap-elab \
  --deps "$core" "$out/leapmeta" leapmeta > "$out/leapmeta.log" 2>&1
git -C "$tree" worktree remove --force "$p"
python3 - "$out/leapmeta/summary.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
if not (s.get('complete') and s.get('compatibleOnOwnImports') == s.get('expected')):
    sys.exit(f'LeapMeta not compatible: {s}')
PY
# The set's leapmeta-key: SHA-256 over LeapMeta.lean and LeapMeta/**/*.lean, each framed as its path under elab/lean-meta, NUL,
# its length in decimal, NUL, its bytes, in path order (bench/remote/leapmeta-key.py's), which the runtime compares with
# its own sources' before it runs on the set.
python3 - "$tree/elab/lean-meta" > "$out/leapmeta/set/leapmeta-key" <<'PY'
import hashlib, pathlib, sys
root = pathlib.Path(sys.argv[1])
h = hashlib.sha256()
for f in sorted([root / 'LeapMeta.lean', *(root / 'LeapMeta').rglob('*.lean')], key=lambda f: f.relative_to(root).as_posix()):
    b = f.read_bytes()
    h.update(f.relative_to(root).as_posix().encode() + b'\0' + str(len(b)).encode() + b'\0' + b)
print(h.hexdigest())
PY
git -C "$tree" rev-parse HEAD > "$out/leapmeta/set/leapmeta-revision"
cp "$out/leapmeta/set/leapmeta-revision" "$out/leapmeta/set/producer-revision"
(cd "$tree/elab" && LEAP_TOOLCHAIN=$out/leapmeta/set ./native.sh target/release/leap-elab) > "$out/native.log" 2>&1
