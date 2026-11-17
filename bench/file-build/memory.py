#!/usr/bin/env python3
"""memory.py OUT COMMAND...: sample a command's simultaneous process-tree RSS into OUT/memory.json."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def resident(pid):
    try:
        for line in Path(f'/proc/{pid}/status').read_text().splitlines():
            if line.startswith('VmRSS:'):
                return int(line.split()[1]) * 1024
    except (FileNotFoundError, ProcessLookupError):
        pass
    return 0


def descendants(pid):
    found, todo = set(), [pid]
    while todo:
        parent = todo.pop()
        try:
            for task in Path(f'/proc/{parent}/task').iterdir():
                for child in map(int, (task / 'children').read_text().split()):
                    if child not in found:
                        found.add(child)
                        todo.append(child)
        except (FileNotFoundError, ProcessLookupError):
            pass
    return found


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    budget = Path('/sys/fs/cgroup/user.slice/user-1000.slice/user@1000.service/leap.slice/memory.current')
    deadline = time.monotonic() + 7200
    while int(budget.read_text()) + 8 * 2**30 >= 27 * 2**30:
        if time.monotonic() >= deadline:
            sys.exit('no room for stock memory baseline within two hours')
        time.sleep(30)
    command = sys.argv[2:]
    result = {'peakResident': 0, 'sampleIntervalMillis': 250, 'leanThreads': 1, 'command': command, 'exitCode': None}

    def save():
        tmp = out / 'memory.json.tmp'
        tmp.write_text(json.dumps(result) + '\n')
        os.replace(tmp, out / 'memory.json')

    save()
    process = subprocess.Popen(command)
    try:
        while True:
            rss = resident(process.pid) + sum(resident(p) for p in descendants(process.pid))
            if rss > result['peakResident']:
                result['peakResident'] = rss
                save()
            code = process.poll()
            if code is not None:
                result['exitCode'] = code
                save()
                return code
            time.sleep(.25)
    finally:
        if process.poll() is None:
            process.terminate()
            process.wait()


if __name__ == '__main__':
    sys.exit(main())
