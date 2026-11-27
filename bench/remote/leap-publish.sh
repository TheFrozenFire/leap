#!/usr/bin/env bash
# leap-publish.sh SET: publish SET (leap-refresh.sh's OUT/leapmeta/set) as deps/leap in the shared data's working copy,
# under shared-write: its manifest, format, builtin data and tags, and every artifact its manifest names hard-linked from
# SET's store or the current deps/leap's, so that the published set is whole; it replaces the previous one.
set -euo pipefail
set=$1 d=$HOME/code/leap-scratch/deps
python3 - "$set" "$d" <<'PY'
import os, shutil, sys
src, d = sys.argv[1:]
new = f'{d}/leap.new'
shutil.rmtree(new, ignore_errors=True)
os.makedirs(f'{new}/artifacts')
for line in open(f'{src}/modules.txt'):
    module, h = line.split()
    found = next(p for p in (f'{src}/artifacts/{h}.leap', f'{d}/leap/artifacts/{h}.leap', f'{d}/ours/artifacts/{h}.leap') if os.path.exists(p))
    os.link(found, f'{new}/artifacts/{h}.leap')
for f in ('modules.txt', 'format', 'head.jsonl', 'builtin-parser.jsonl', 'leapmeta-revision', 'leapmeta-source'):
    shutil.copy(f'{src}/{f}', f'{new}/{f}')
shutil.rmtree(f'{d}/leap', ignore_errors=True)
os.rename(new, f'{d}/leap')
print('deps/leap:', sum(1 for _ in open(f'{d}/leap/modules.txt')), 'modules, LeapMeta of', open(f'{d}/leap/leapmeta-revision').read().strip())
PY
