"""cgroup-anon-peak.py STAT OUT: sample the anonymous memory of the cgroup whose memory.stat is STAT every 10 ms until
SIGTERM, then write to OUT its peak in bytes, when it was reached in milliseconds after the start, and the own peaks of
the build's elaborator and kernel worker processes (leap-elab's `build-worker` and `kernel-worker`, each process's
resident anonymous memory; 0 for a build that has none).

Anonymous memory is charged to the cgroup that allocates it, so the peak does not depend on which earlier process read
the files a build reads (the kernel charges cached file pages to the cgroup that read them first), and a 10 ms interval
catches a child's short peak. The cgroup's peak is the processes' sum at one instant: the elaborator's own peak repeats
from run to run, while the kernel worker's memory at that instant does not, so the landing gate scores each process's
own."""
import os
import signal
import sys
import time

stat, out = sys.argv[1:]
procs = os.path.join(os.path.dirname(stat), 'cgroup.procs')
ROLES = {b'build-worker': 'elaborator', b'kernel-worker': 'kernel'}
peak = when = 0
peaks = dict.fromkeys(ROLES.values(), 0)
start = time.monotonic()


def stop(*_):
    raise SystemExit


def role(pid):
    """The pid's process's role, from its command line as of now, or None. Read at every sample: a worker is forked from
    another process and then executes leap-elab, so until then its command line is its parent's."""
    try:
        with open(f'/proc/{pid}/cmdline', 'rb') as f:
            args = f.read().split(b'\0')
    except OSError:
        return None
    return ROLES.get(args[1]) if len(args) > 1 else None


signal.signal(signal.SIGTERM, stop)
try:
    with open(stat) as f, open(procs) as p:
        while True:
            f.seek(0)
            for line in f.read().splitlines():
                key, value = line.split()
                if key == 'anon':
                    if int(value) > peak:
                        peak, when = int(value), round(1000 * (time.monotonic() - start))
                    break
            p.seek(0)
            for pid in p.read().split():
                if (r := role(pid)) is None:
                    continue
                try:
                    with open(f'/proc/{pid}/status') as s:
                        anon = next(int(l.split()[1]) * 1024 for l in s if l.startswith('RssAnon:'))
                except (OSError, StopIteration):
                    continue
                peaks[r] = max(peaks[r], anon)
            time.sleep(0.01)
finally:
    with open(out, 'w') as f:
        f.write(f'{peak} {when} {peaks["elaborator"]} {peaks["kernel"]}\n')
