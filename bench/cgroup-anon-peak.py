"""cgroup-anon-peak.py STAT OUT: sample the anonymous memory of the cgroup whose memory.stat is STAT every 10 ms until
SIGTERM, then write to OUT its peak in bytes and when it was reached, in milliseconds after the start.

Anonymous memory is charged to the cgroup that allocates it, so the peak does not depend on which earlier process read
the files a build reads (the kernel charges cached file pages to the cgroup that read them first), and a 10 ms interval
catches a child's short peak."""
import signal
import sys
import time

stat, out = sys.argv[1:]
peak = when = 0
start = time.monotonic()


def stop(*_):
    raise SystemExit


signal.signal(signal.SIGTERM, stop)
try:
    with open(stat) as f:
        while True:
            f.seek(0)
            for line in f.read().splitlines():
                key, value = line.split()
                if key == 'anon':
                    if int(value) > peak:
                        peak, when = int(value), round(1000 * (time.monotonic() - start))
                    break
            time.sleep(0.01)
finally:
    with open(out, 'w') as f:
        f.write(f'{peak} {when}\n')
