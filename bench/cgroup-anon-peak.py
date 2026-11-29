"""cgroup-anon-peak.py STAT OUT: sample the memory of the cgroup whose memory.stat is STAT every 10 ms until SIGTERM, then
write to OUT the peak of its anonymous memory and the peak of its anonymous memory plus the page cache it read, each in
bytes followed by when it was reached, in milliseconds after the start, and that second peak's two parts.

Anonymous memory is charged to the cgroup that allocates it, once however many forked processes share a page. The page
cache it read is the smaller of the page cache charged to the cgroup (memory.stat's `file`) and the bytes its processes
fetched from storage (/proc/PID/io's `read_bytes`, summed over the cgroup's processes, each counting the children it
reaped). From cold caches (its callers drop them first) a page is fetched once, by the process that first reads it,
readahead included, and stays charged unless reclaimed: the read bytes are the file memory the build makes the machine
hold, whichever of its processes map the pages or how many, without the pages it writes, which are charged as they are
written and are not fetched when read back. The charge bounds them where reclaim drops pages it fetched."""
import os
import signal
import sys
import time

stat, out = sys.argv[1:]
procs = os.path.join(os.path.dirname(stat), 'cgroup.procs')
anon_peak = anon_when = total_peak = total_when = total_anon = total_file = 0
start = time.monotonic()


def read_bytes():
    """The bytes the cgroup's live processes and those they reaped fetched from storage."""
    total = 0
    with open(procs) as f:
        pids = f.read().split()
    for pid in pids:
        try:
            with open(f'/proc/{pid}/io') as f:
                total += next(int(line.split()[1]) for line in f if line.startswith('read_bytes:'))
        except OSError:
            # Gone, or exited and not yet reaped (a zombie's io is unreadable): its parent counts it once reaped.
            pass
    return total


def stop(*_):
    raise SystemExit


signal.signal(signal.SIGTERM, stop)
try:
    with open(stat) as f:
        while True:
            f.seek(0)
            values = dict(line.split() for line in f.read().splitlines())
            anon, file = int(values['anon']), min(int(values['file']), read_bytes())
            millis = round(1000 * (time.monotonic() - start))
            if anon > anon_peak:
                anon_peak, anon_when = anon, millis
            if anon + file > total_peak:
                total_peak, total_when, total_anon, total_file = anon + file, millis, anon, file
            time.sleep(0.01)
except SystemExit:
    # Only a sampling stopped by SIGTERM is the build's whole run: a failed one writes no peak.
    with open(out, 'w') as f:
        f.write(f'{anon_peak} {anon_when} {total_peak} {total_when} {total_anon} {total_file}\n')
