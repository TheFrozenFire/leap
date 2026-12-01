#!/usr/bin/env python3
"""touched.py PID OUT: until process PID exits, every second, the resident pages each lane of its build (a process
forked from it that is not a kernel worker) maps from each file, from /proc/LANE/pagemap: module artifacts (`.oleap`) by
section (constants, records, entries, module, kernel) and whether they are the dependency set's or the build's own,
other files by kind. OUT (jsonl) gets each lane's last sample before it exited: {pid, samples, bytes: {kind: n}}."""
import json, os, struct, sys, time

root, out = int(sys.argv[1]), sys.argv[2]
PAGE = os.sysconf('SC_PAGE_SIZE')
SECTIONS = {1: 'constants', 2: 'records', 3: 'entries', 4: 'module', 5: 'kernel'}
directories = {}


def directory(path):
    """The artifact's sections as (offset, end, name), from its header's directory."""
    if path not in directories:
        try:
            with open(path, 'rb') as f:
                head = f.read(16)
                header_len = struct.unpack_from('<I', head, 12)[0]
                f.seek(0)
                b = f.read(header_len)
            found = None
            for n in range(1, 6):
                at = header_len - 8 - 56 * n
                if at < 16:
                    break
                count, reserved = struct.unpack_from('<II', b, at)
                if count == n and reserved == 0:
                    found = [(off, off + ln, SECTIONS.get(code, str(code)))
                             for code, _, off, ln in (struct.unpack_from('<IIQQ', b, at + 8 + 56 * i) for i in range(n))]
                    break
            directories[path] = found or []
        except OSError:
            directories[path] = []
    return directories[path]


def kind(path):
    if path.endswith('.oleap') or path.endswith('.leap'):
        return 'artifact (dependencies)' if '/deps/' in path else 'artifact (own)'
    for k in ('.olean', '.ir', '.so', 'term-index', 'nodes.bin', 'name_', 'kernel.image', 'consts.bin', '.leap-terms'):
        if k in path:
            return k
    return 'other'


def touched(pid):
    counts = {}
    try:
        maps = open(f'/proc/{pid}/maps').read().splitlines()
        pm = open(f'/proc/{pid}/pagemap', 'rb')
    except OSError:
        return None
    with pm:
        for line in maps:
            parts = line.split(None, 5)
            if len(parts) < 6 or not parts[5].startswith('/'):
                continue
            start, end = (int(x, 16) for x in parts[0].split('-'))
            offset, path = int(parts[2], 16), parts[5]
            try:
                pm.seek(start // PAGE * 8)
                entries = pm.read((end - start) // PAGE * 8)
            except OSError:
                continue
            k = kind(path)
            sections = directory(path) if k.startswith('artifact') else None
            for i in range(len(entries) // 8):
                if not struct.unpack_from('<Q', entries, i * 8)[0] >> 63:
                    continue
                name = k
                if sections is not None:
                    at = offset + i * PAGE
                    name = f'{k}: ' + next((s for lo, hi, s in sections if lo <= at < hi), 'header')
                counts[name] = counts.get(name, 0) + PAGE
    return counts


def lanes():
    found = []
    for t in os.listdir(f'/proc/{root}/task'):
        for c in open(f'/proc/{root}/task/{t}/children').read().split():
            try:
                cmd = open(f'/proc/{c}/cmdline', 'rb').read().split(b'\0')
            except OSError:
                continue
            if b'build' in cmd[1:2]:
                found.append(int(c))
    return found


last = {}
while os.path.exists(f'/proc/{root}'):
    try:
        for pid in lanes():
            c = touched(pid)
            if c:
                r = last.setdefault(pid, {'pid': pid, 'samples': 0})
                r['samples'] += 1
                r['bytes'] = c
    except OSError:
        pass
    time.sleep(1)
with open(out, 'w') as f:
    for r in last.values():
        f.write(json.dumps(r) + '\n')
