#!/usr/bin/env python3
"""density.py CENSUS OUT [--previous DIR] [--pin PIN]: the structure census of a build (LEAP_STRUCTURE_CENSUS's JSON
lines: role, at, store, entries, bytes, basis) as a table of bytes per entry per store and process role, into
OUT/density.json and OUT/density.md. A lane's rows are taken over the late cohort (the last 40% of the modules by
completion, the order the lanes appended them), as median and 90th percentile; the zygote's are its last sample's.
With --previous (an earlier run's OUT), a store whose median bytes per entry grew more than 10% is flagged, and with
the same --pin (the Mathlib revision both built) so is one whose median entries per module grew more than 10%: the
entries follow what the modules do, so they compare only on the same modules."""
import argparse
import json
import statistics
from pathlib import Path

LATE = 0.4
GROWTH = 0.10


def quantile(values, q):
    values = sorted(values)
    return values[min(len(values) - 1, int(q * len(values)))] if values else 0


def table(rows):
    """{role: {store: {...}}} from the census rows."""
    out = {}
    lanes = [r for r in rows if r['role'] == 'lane']
    order = list(dict.fromkeys(r['at'] for r in lanes))
    late = set(order[int(len(order) * (1 - LATE)):])
    by_store = {}
    for r in lanes:
        if r['at'] in late:
            by_store.setdefault(r['store'], []).append(r)
    out['lane'] = {s: summary(rs) for s, rs in by_store.items()}
    out['lane']['_modules'] = {'late': len(late), 'all': len(order)}
    for role in sorted({r['role'] for r in rows} - {'lane'}):
        mine = [r for r in rows if r['role'] == role]
        last = mine[-1]['at']
        out[role] = {r['store']: summary([r]) for r in mine if r['at'] == last}
        out[role]['_at'] = last
    return out


def summary(rs):
    entries = [r['entries'] for r in rs]
    bytes_ = [r['bytes'] for r in rs]
    per = [r['bytes'] / r['entries'] for r in rs if r['entries']]
    return {'basis': rs[0]['basis'], 'entries': statistics.median(entries), 'entries_p90': quantile(entries, 0.9),
            'bytes': statistics.median(bytes_), 'bytes_p90': quantile(bytes_, 0.9),
            'per_entry': statistics.median(per) if per else None}


def flags(now, before, same_pin):
    out = []
    for role, stores in now.items():
        for store, s in stores.items():
            b = before.get(role, {}).get(store)
            if store.startswith('_') or not b:
                continue
            if s['per_entry'] and b['per_entry'] and s['per_entry'] > b['per_entry'] * (1 + GROWTH):
                out.append(f"{role} {store}: {b['per_entry']:.1f} -> {s['per_entry']:.1f} bytes per entry")
            if same_pin and b['entries'] and s['entries'] > b['entries'] * (1 + GROWTH):
                out.append(f"{role} {store}: {b['entries']:.0f} -> {s['entries']:.0f} entries")
    return out


def markdown(t, pin, flagged):
    lines = [f'# Structure density{f" (Mathlib {pin})" if pin else ""}', '']
    for role, stores in t.items():
        meta = {k: v for k, v in stores.items() if k.startswith('_')}
        lines += [f'## {role} {json.dumps(meta)}', '',
                  '| store | basis | entries (median, p90) | bytes per entry | MiB (median, p90) |', '|---|---|---|---|---|']
        rows = sorted(((k, v) for k, v in stores.items() if not k.startswith('_')), key=lambda kv: -kv[1]['bytes'])
        for store, s in rows:
            per = f"{s['per_entry']:.1f}" if s['per_entry'] else ''
            lines.append(f"| {store} | {s['basis']} | {s['entries']:.0f}, {s['entries_p90']:.0f} | {per} | "
                         f"{s['bytes'] / 2**20:.2f}, {s['bytes_p90'] / 2**20:.2f} |")
        lines.append('')
    lines += ['## Against the previous run', ''] + ([f'- {f}' for f in flagged] or ['- nothing grew more than 10%'])
    return '\n'.join(lines) + '\n'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('census', type=Path)
    ap.add_argument('out', type=Path)
    ap.add_argument('--previous', type=Path)
    ap.add_argument('--pin')
    a = ap.parse_args()
    rows = [json.loads(line) for line in a.census.read_text().splitlines() if line.strip()]
    t = table(rows)
    flagged = []
    if a.previous and (a.previous / 'density.json').is_file():
        prev = json.loads((a.previous / 'density.json').read_text())
        flagged = flags(t, prev['table'], bool(a.pin) and prev.get('pin') == a.pin)
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / 'density.json').write_text(json.dumps({'pin': a.pin, 'table': t, 'flags': flagged}, indent=1) + '\n')
    (a.out / 'density.md').write_text(markdown(t, a.pin, flagged))
    print('\n'.join(flagged) if flagged else 'density: nothing grew more than 10%')


if __name__ == '__main__':
    main()
