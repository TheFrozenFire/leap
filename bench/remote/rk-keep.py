#!/usr/bin/env python3
"""rk-keep.py OUT: the Lake artifact hashes the host's kernel worktrees' builds name (their .hash files), one per line,
into OUT: the kernel VMs' working set of Lake's artifact cache (kernel-vm.sh copies it, vm-setup.sh keeps it when the
disk runs short)."""
import glob, os, sys
hs = set()
for root in glob.glob(os.path.expanduser('~/code/leap-kernel-worktrees/*/kernel/verification/aeneas/lean/.lake')):
    for dp, _, fn in os.walk(root):
        for f in fn:
            if f.endswith('.hash'):
                try:
                    hs.add(open(os.path.join(dp, f)).read().strip())
                except OSError:
                    pass
tmp = f'{sys.argv[1]}.{os.getpid()}.tmp'
open(tmp, 'w').writelines(f'{h}\n' for h in sorted(hs))
os.replace(tmp, sys.argv[1])
