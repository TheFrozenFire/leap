#!/usr/bin/env python3
"""check-fresh.py CHECKOUT MANIFEST: make cargo's freshness of CHECKOUT's sources follow their content.

Cargo judges a source fresh by its mtime against its target's last build, so a file whose content changed while its
mtime stayed older than that build (a worktree made again at the same path, a file copied with its mtime) would pass for
built. MANIFEST holds the hashes of the checkout's files (tracked and untracked, not ignored) at the target's last check:
every file whose content differs from it, or that it lacks, gets the current time as its mtime, and MANIFEST then holds
the current hashes. remote-run runs it on a host slot before `cargo check`."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

checkout, manifest = Path(sys.argv[1]), Path(sys.argv[2])
names = subprocess.run(['git', '-C', str(checkout), 'ls-files', '-z', '--cached', '--others', '--exclude-standard'],
                       capture_output=True, check=True).stdout.decode().split('\0')
current = {}
for name in names:
    path = checkout / name
    if name and path.is_file() and not path.is_symlink():
        current[name] = hashlib.sha1(path.read_bytes()).hexdigest()
previous = json.loads(manifest.read_text()) if manifest.is_file() else {}
for name, digest in current.items():
    if previous.get(name) != digest:
        os.utime(checkout / name)
manifest.parent.mkdir(parents=True, exist_ok=True)
tmp = manifest.with_suffix('.tmp')
tmp.write_text(json.dumps(current))
tmp.replace(manifest)
