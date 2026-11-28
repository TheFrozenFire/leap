"""cgroup-anon-peak.py STAT OUT: sample the memory of the cgroup whose memory.stat is STAT every 10 ms until SIGTERM, then
write to OUT the peak of its anonymous memory and the peak of its anonymous memory plus the page cache charged to it
(memory.stat's `file`), each in bytes followed by when it was reached, in milliseconds after the start, and that second
peak's two parts.

Anonymous memory is charged to the cgroup that allocates it, once however many forked processes share a page. A file
page is charged to the cgroup that brought it into the page cache, by reading or writing it, so a build measured from
cold caches (its callers drop them first) is charged every file page it reads, readahead included, and every page it
writes: the file memory the build makes the machine hold, whichever of its processes map the pages or how many."""
import signal
import sys
import time

stat, out = sys.argv[1:]
anon_peak = anon_when = total_peak = total_when = total_anon = total_file = 0
start = time.monotonic()


def stop(*_):
    raise SystemExit


signal.signal(signal.SIGTERM, stop)
try:
    with open(stat) as f:
        while True:
            f.seek(0)
            values = dict(line.split() for line in f.read().splitlines())
            anon, file = int(values['anon']), int(values['file'])
            millis = round(1000 * (time.monotonic() - start))
            if anon > anon_peak:
                anon_peak, anon_when = anon, millis
            if anon + file > total_peak:
                total_peak, total_when, total_anon, total_file = anon + file, millis, anon, file
            time.sleep(0.01)
finally:
    with open(out, 'w') as f:
        f.write(f'{anon_peak} {anon_when} {total_peak} {total_when} {total_anon} {total_file}\n')
