#!/usr/bin/env python3
"""cow.py PID OUT (run as root): every 10 s while PID (a lanes build's forking process) lives, for each lane forked from
it, the zygote's resident anonymous pages and how many of them the lane still shares (the same page frame at the same
address, read from /proc/*/pagemap), has copied (another frame: the lane wrote the page) or has dropped (not resident),
per mapping class (`[anon:mimalloc]`, other anonymous mappings), as OUT (jsonl, a row per sample)."""
import json, os, struct, sys, time

zygote, out = int(sys.argv[1]), sys.argv[2]
PAGE = os.sysconf('SC_PAGE_SIZE')


def anon_ranges(pid):
    ranges = []
    for line in open(f'/proc/{pid}/maps'):
        parts = line.split()
        if len(parts) < 6 or not parts[5].startswith('/'):
            a, b = (int(x, 16) for x in parts[0].split('-'))
            name = parts[5] if len(parts) > 5 else ''
            if name not in ('[stack]', '[vvar]', '[vdso]', '[vsyscall]'):
                ranges.append((a, b, 'mimalloc' if 'mimalloc' in name else 'other'))
    return ranges


def frames(pid, a, b):
    """The page frame of each resident page in [a, b), or 0."""
    with open(f'/proc/{pid}/pagemap', 'rb') as f:
        f.seek(a // PAGE * 8)
        data = f.read((b - a) // PAGE * 8)
    out = []
    for (e,) in struct.iter_unpack('<Q', data):
        out.append(e & ((1 << 55) - 1) if e >> 63 & 1 else 0)
    return out


def lanes(pid):
    cmd = open(f'/proc/{pid}/cmdline', 'rb').read()
    found = []
    for t in os.listdir(f'/proc/{pid}/task'):
        for c in open(f'/proc/{pid}/task/{t}/children').read().split():
            try:
                if open(f'/proc/{c}/cmdline', 'rb').read() == cmd:
                    found.append(int(c))
            except OSError:
                pass
    return found


start = time.monotonic()
with open(out, 'w') as f:
    while os.path.exists(f'/proc/{zygote}'):
        try:
            ls = lanes(zygote)
            if ls:
                ranges = anon_ranges(zygote)
                z = {r: frames(zygote, *r[:2]) for r in ranges}
                row = {'t': round(time.monotonic() - start), 'zygote_resident': {}, 'lanes': []}
                for (a, b, cls), fr in z.items():
                    row['zygote_resident'][cls] = row['zygote_resident'].get(cls, 0) + sum(1 for x in fr if x) * PAGE
                for lane in ls:
                    counts = {}
                    for (a, b, cls), zf in z.items():
                        try:
                            lf = frames(lane, a, b)
                        except OSError:
                            continue
                        c = counts.setdefault(cls, {'shared': 0, 'copied': 0, 'dropped': 0})
                        for x, y in zip(zf, lf):
                            if x:
                                c['shared' if y == x else 'copied' if y else 'dropped'] += PAGE
                    row['lanes'].append({'pid': lane, 'pages': counts})
                f.write(json.dumps(row) + '\n'); f.flush()
        except (OSError, ProcessLookupError):
            pass
        time.sleep(10)
