#!/usr/bin/env python3
"""artifact-format.py changed A B: exits 0 when the commits from A to B change the module artifacts' format, the
fingerprint leap-elab's build.rs takes of the sources defining what an artifact's sections hold (its list, at B, of
files and directories under elab/), of build.rs itself and of the toolchain pins; 1 otherwise. A change means every
published dependency set is unreadable to B's elaborator (land makes them again, deps-sets.sh).
artifact-format.py key REV: a key of REV's format, the same for revisions whose format is the same (the git objects of
those sources at REV)."""
import hashlib
import re
import subprocess
import sys


def git(*args):
    return subprocess.run(['git', *args], capture_output=True, text=True, check=True).stdout


def covered(rev):
    build = git('show', f'{rev}:elab/build.rs')
    listed = build[build.index('let mut format'):build.index('LEAP_ARTIFACT_FORMAT')]
    paths = [re.sub(r'^elab/\.\./', '', 'elab/' + p) for p in re.findall(r'"([^"]+)"', listed)]
    return paths + ['elab/build.rs', 'lean-toolchain', 'elab/lean-toolchain', 'elab/rust-toolchain.toml']


match sys.argv[1:]:
    case ['changed', a, b]:
        paths = covered(b)
        changed = git('diff', '--name-only', a, b).split()
        sys.exit(0 if any(f == c or f.startswith(c.rstrip('/') + '/') for f in changed for c in paths) else 1)
    case ['key', rev]:
        print(hashlib.sha256(git('ls-tree', '-r', rev, '--', *covered(rev)).encode()).hexdigest()[:16])
    case _:
        sys.exit('usage: artifact-format.py changed A B | key REV')
