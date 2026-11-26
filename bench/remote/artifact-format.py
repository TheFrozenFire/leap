#!/usr/bin/env python3
"""artifact-format.py changed A B: exits 0 when the commits from A to B change the module artifacts' format, the
fingerprint leap-elab's build.rs takes of the sources defining what an artifact's sections hold (its list, at B, of
files and directories under elab/), of build.rs itself and of the toolchain pins; 1 otherwise. A change means every
published dependency set is unreadable to B's elaborator (land rebuilds them, deps-sets.sh)."""
import re
import subprocess
import sys

_, cmd, a, b = sys.argv
assert cmd == 'changed'


def git(*args):
    return subprocess.run(['git', *args], capture_output=True, text=True, check=True).stdout


build = git('show', f'{b}:elab/build.rs')
listed = build[build.index('let mut format'):build.index('LEAP_ARTIFACT_FORMAT')]
covered = [re.sub(r'^elab/\.\./', '', 'elab/' + p) for p in re.findall(r'"([^"]+)"', listed)]
covered += ['elab/build.rs', 'lean-toolchain', 'elab/lean-toolchain', 'elab/rust-toolchain.toml']
changed = git('diff', '--name-only', a, b).split()
sys.exit(0 if any(f == c or f.startswith(c.rstrip('/') + '/') for f in changed for c in covered) else 1)
