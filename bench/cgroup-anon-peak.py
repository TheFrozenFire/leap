"""cgroup-anon-peak.py STAT OUT: sample the memory of the cgroup whose memory.stat is STAT until SIGTERM, then write to
OUT the peak of its anonymous memory and the peak of its anonymous memory plus its processes' file-backed and shared
PSS, each in bytes followed by when it was reached, in milliseconds after the start, and that second peak's two parts.

Anonymous memory is charged to the cgroup that allocates it, once however many forked processes share a page, so the
anonymous peak does not depend on which earlier process read the files a build reads (the kernel charges cached file
pages to the cgroup that read them first), and a 10 ms interval catches a child's short peak. The file-backed and
shared share of each process comes from its smaps_rollup (Pss_File, Pss_Shmem): a walk of its page tables, so it is
reread at most every second and no sooner than 50 times as long as the last walk of all the cgroup's processes took;
file-backed memory changes slowly, and between walks the total takes the last one."""
import os
import signal
import sys
import time

stat, out = sys.argv[1:]
procs = os.path.join(os.path.dirname(stat), 'cgroup.procs')
anon_peak = anon_when = total_peak = total_when = total_anon = total_file = 0
file_pss = 0
next_walk = 0.0
start = time.monotonic()


def stop(*_):
    raise SystemExit


def walk():
    """The file-backed and shared PSS of the cgroup's processes, in bytes."""
    total = 0
    try:
        pids = open(procs).read().split()
    except OSError:
        return 0
    for pid in pids:
        try:
            for line in open(f'/proc/{pid}/smaps_rollup'):
                if line.startswith(('Pss_File:', 'Pss_Shmem:')):
                    total += int(line.split()[1]) * 1024
        except OSError:
            pass
    return total


signal.signal(signal.SIGTERM, stop)
try:
    with open(stat) as f:
        while True:
            now = time.monotonic()
            if now >= next_walk:
                file_pss = walk()
                took = time.monotonic() - now
                next_walk = now + max(1.0, 50 * took)
            f.seek(0)
            for line in f.read().splitlines():
                key, value = line.split()
                if key == 'anon':
                    anon = int(value)
                    millis = round(1000 * (time.monotonic() - start))
                    if anon > anon_peak:
                        anon_peak, anon_when = anon, millis
                    if anon + file_pss > total_peak:
                        total_peak, total_when, total_anon, total_file = anon + file_pss, millis, anon, file_pss
                    break
            time.sleep(0.01)
finally:
    with open(out, 'w') as f:
        f.write(f'{anon_peak} {anon_when} {total_peak} {total_when} {total_anon} {total_file}\n')
