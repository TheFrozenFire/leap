#!/usr/bin/env python3
"""artifact-format.py changed A B: exits 0 when the module artifacts' format differs between commits A and B, 1
otherwise. A revision's format is what its elab/src/artifact.rs records of it (`FORMAT`, the hashes of the bytes each
encoding writes for its fixtures, which the elaborator's tests check, with the container `VERSION` and the `LEAN`
version): a change means every published dependency set is unreadable to B's elaborator (land
makes them again, deps-sets.sh).
artifact-format.py key REV: a key of REV's format, the same for revisions of the same format."""
import hashlib
import re
import subprocess
import sys


def git(*args):
    return subprocess.run(['git', *args], capture_output=True, text=True, check=True).stdout


def identity(rev):
    source = git('show', f'{rev}:elab/src/artifact.rs')
    parts = [m.group(0) for pattern in (r'pub const FORMAT: [^=]*= \[.*?\];', r'const VERSION: u32 = \d+;', r'const LEAN: [^;]*;')
             for m in [re.search(pattern, source, re.S)] if m]
    return '\n'.join(parts)


match sys.argv[1:]:
    case ['changed', a, b]:
        sys.exit(0 if identity(a) != identity(b) else 1)
    case ['key', rev]:
        print(hashlib.sha256(identity(rev).encode()).hexdigest()[:16])
    case _:
        sys.exit('usage: artifact-format.py changed A B | key REV')
