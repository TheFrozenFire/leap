#!/usr/bin/env python3
"""follow.py SSH_CONFIG ID JOBDIR: stream a detached remote-run job's output until it exits, surviving dropped
connections.

The job (remote-run starts it on VM ID) writes JOBDIR/out and JOBDIR/err as it runs and JOBDIR/status (its exit
status) once it has exited and its outputs are listed. Every second this asks the VM, over ssh, for the bytes of out
and err after the ones already copied, and copies them to this process's stdout and stderr; it exits with the job's
status once status exists and out and err are drained. When ssh fails it retries with backoff (2 s doubling to 60 s)
and gives up, exiting 255, after 60 minutes without a connection."""
import subprocess, sys, time

config, vm, jobdir = sys.argv[1:]
sep = b'\0remote-run-follow\0'
offsets = [0, 0]
script = ('cd {d} && tail -c +{o} out; printf "\\0remote-run-follow\\0"; tail -c +{e} err; '
          'printf "\\0remote-run-follow\\0"; if [ -e status ]; then cat status; fi')
delay, down_since = 2, None
while True:
    cmd = script.format(d=jobdir, o=offsets[0] + 1, e=offsets[1] + 1)
    r = subprocess.run(['ssh', '-F', config, vm, cmd], capture_output=True)
    parts = r.stdout.split(sep)
    if r.returncode != 0 or len(parts) != 3:
        now = time.monotonic()
        down_since = down_since or now
        if now - down_since > 3600:
            print(f'remote: lost the connection to {vm} for 60 minutes; the job may still be running there '
                  f'({jobdir})', file=sys.stderr, flush=True)
            sys.exit(255)
        print(f'remote: connection to {vm} failed (ssh exit {r.returncode}: {r.stderr.decode(errors="replace").strip()[-200:]}); '
              f'retrying in {delay} s', file=sys.stderr, flush=True)
        time.sleep(delay)
        delay = min(delay * 2, 60)
        continue
    if down_since:
        print(f'remote: reconnected to {vm}', file=sys.stderr, flush=True)
    delay, down_since = 2, None
    out, err, status = parts
    for i, (data, stream) in enumerate(((out, sys.stdout.buffer), (err, sys.stderr.buffer))):
        if data:
            stream.write(data)
            stream.flush()
            offsets[i] += len(data)
    if status.strip() and not out and not err:
        sys.exit(int(status))
    if not out and not err:
        time.sleep(1)
