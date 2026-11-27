#!/usr/bin/env python3
"""census.py PID OUT: every second until process PID exits, the memory of PID's process tree by mapping, as OUT (jsonl, a
row per sample): per process its role (a leap-elab build, lane or worker; any other process by name), and per mapping
class its Size (mapped), Rss, Pss, Shared_Clean, Shared_Dirty, Private_Clean, Private_Dirty and Anonymous bytes (smaps). A file mapping's
class is its path with hashes collapsed; an anonymous mapping's class is `anon` and, in a process forked from a build
(a lane), `anon inherited` when the mapping's start address is one of the forking process's anonymous mappings
(the zygote's heap, whose pages the lane shares until it writes them) or `anon own`."""
import json, os, re, sys, time

root, out = int(sys.argv[1]), sys.argv[2]
FIELDS = ('Size', 'Rss', 'Pss', 'Shared_Clean', 'Shared_Dirty', 'Private_Clean', 'Private_Dirty', 'Anonymous')
HEX = re.compile(r'[0-9a-f]{8,}')


def children(pid):
    found = []
    try:
        for t in os.listdir(f'/proc/{pid}/task'):
            found += [int(c) for c in open(f'/proc/{pid}/task/{t}/children').read().split()]
    except OSError:
        pass
    return found


def tree(pid):
    rows = [(pid, None)]
    i = 0
    while i < len(rows):
        rows += [(c, rows[i][0]) for c in children(rows[i][0])]
        i += 1
    return rows


def cmdline(pid):
    try:
        return open(f'/proc/{pid}/cmdline', 'rb').read()
    except OSError:
        return None


def role(pid):
    try:
        args = open(f'/proc/{pid}/cmdline', 'rb').read().split(b'\0')
        name = open(f'/proc/{pid}/comm').read().strip()
    except OSError:
        return None
    if os.path.basename(args[0].decode(errors='replace')) == 'leap-elab' and len(args) > 1:
        return args[1].decode()
    return name


def starts(pid):
    try:
        return {int(l.split('-', 1)[0], 16) for l in open(f'/proc/{pid}/maps') if len(l.split()) < 6 or not l.split()[5].startswith('/')}
    except OSError:
        return set()


def smaps(pid, inherited):
    classes, cls = {}, None
    try:
        lines = open(f'/proc/{pid}/smaps').read().splitlines()
    except OSError:
        return None
    for line in lines:
        head = line.split()
        if head and '-' in head[0] and ':' not in head[0]:
            path = head[5] if len(head) > 5 else ''
            if path.startswith('/'):
                cls = HEX.sub('H', path)
            elif inherited is None:
                cls = 'anon' if not path or path == '[heap]' else path
            else:
                cls = 'anon inherited' if int(head[0].split('-', 1)[0], 16) in inherited else 'anon own'
            classes.setdefault(cls, dict.fromkeys(FIELDS, 0))
        elif head and head[0].rstrip(':') in FIELDS and cls is not None:
            classes[cls][head[0].rstrip(':')] += int(head[1]) << 10
    return {c: v for c, v in classes.items() if v['Rss']}


forks = {}  # a build process's anonymous mappings, as its lanes inherit them
start = time.monotonic()
with open(out, 'w') as f:
    while os.path.exists(f'/proc/{root}'):
        row = {'t': round(time.monotonic() - start, 1), 'processes': []}
        procs = tree(root)
        cmd = {pid: cmdline(pid) for pid, _ in procs}
        # A lane is forked without an exec: its command line is its parent's.
        lane = {pid for pid, parent in procs if parent is not None and cmd[pid] is not None and cmd[pid] == cmd.get(parent)}
        for pid, _ in procs:
            # A process's anonymous mappings up to its first fork of a lane: what its lanes inherit.
            if pid not in lane and not any(p == pid and c in lane for c, p in procs):
                forks[pid] = starts(pid)
        for pid, parent in procs:
            inherited = forks.get(parent, set()) if pid in lane else None
            m = smaps(pid, inherited)
            if m is not None:
                row['processes'].append({'pid': pid, 'parent': parent, 'role': 'lane' if pid in lane else role(pid), 'classes': m})
        f.write(json.dumps(row) + '\n')
        f.flush()
        time.sleep(1)
