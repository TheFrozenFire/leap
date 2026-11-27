#!/usr/bin/env bash
# leap-publish.sh SET KEY: publish SET (leap-refresh.sh's OUT/leapmeta/set) as deps/leap/KEY in the shared data's working
# copy, under shared-write: its manifest, format, builtin data and tags, and every artifact its manifest names hard-linked
# from SET's store or a published set's, so that the published set is whole.
set -euo pipefail
set=$1 key=$2 d=$HOME/code/leap-scratch/deps
python3 - "$set" "$d" "$key" <<'PY'
import os, shutil, sys
import glob
src, d, key = sys.argv[1:]
new, dest = f'{d}/leap/{key}.new', f'{d}/leap/{key}'
shutil.rmtree(new, ignore_errors=True)
os.makedirs(f'{new}/artifacts')
for line in open(f'{src}/modules.txt'):
    module, h = line.split()
    found = next(p for p in [f'{src}/artifacts/{h}.leap', *glob.glob(f'{d}/leap/*/artifacts/{h}.leap'), f'{d}/ours/artifacts/{h}.leap'] if os.path.exists(p))
    os.link(found, f'{new}/artifacts/{h}.leap')
for f in ('modules.txt', 'format', 'head.jsonl', 'builtin-parser.jsonl', 'leapmeta-revision', 'producer-revision', 'leapmeta-source'):
    shutil.copy(f'{src}/{f}', f'{new}/{f}')
shutil.rmtree(dest, ignore_errors=True)
os.rename(new, dest)
print(f'deps/leap/{key}:', sum(1 for _ in open(f'{dest}/modules.txt')), 'modules, LeapMeta of', open(f'{dest}/leapmeta-revision').read().strip())
PY
