#!/usr/bin/env python3
"""span.py: the 8-core span of a build, leap's speed number.

A build trace (`trace.jsonl` in a file build's output directory) lists the build's units of work, one JSON object per
line: `{"unit", "module", "stage", "instructions", "after": [unit...], "resource": null|name}`, plus optional
`"perCore": true`. Stages: `startup`, `elaborate`, `check`, `compile`, `native`, `write` and the build's `end` (after
which the dependencies' native libraries compile, stage `native` without a module) are units of the dependency graph;
`restore` records are not units but the cost of installing MODULE in a process that did not build it.

The span is the makespan in instructions of a deterministic list schedule of the trace on CORES cores: whenever a core
is free, it runs the ready unit with the longest instruction path to the end of the build (ties by unit name) whose
resource no running unit holds, on the free core where it costs least (ties by core number). A unit occupies one core
for its instructions plus what placing it there costs: a `perCore` startup unit is not scheduled but charged once to
each core before its first unit, and an `elaborate` unit pays, on a core that lacks them, the `restore` records of the
modules its module imports, directly or not, that another core built or restored. The span falls to total/CORES when
the build parallelizes and to its critical path when it serializes.

A span can also weigh units otherwise than by their user instructions, for comparing models of the speed number with
wall time (bench/wall-report.py): `weigh` gives a record's weight, or None for one without the data it needs
(native compiles in child processes, startup, restores), which then counts its instructions scaled by the weighed
records' weight per instruction. CPU_TIME weighs by the user and kernel CPU time the trace records per unit.

stock_trace gives stock Lean's trace from its per-module instructions (a baseline.jsonl) on the import graph of the
project's export (modules.txt, imports.txt): one `elaborate` unit per module, after its imports.

span.py TRACE... prints each trace's span, total instructions and critical path."""
from dataclasses import dataclass, field
import heapq
import json
from pathlib import Path
import sys

CORES = 8


@dataclass
class Unit:
    name: str
    module: str
    stage: str
    instructions: int
    after: list
    resource: str | None = None
    rank: int = 0
    successors: list = field(default_factory=list)


@dataclass
class Trace:
    units: dict
    restore: dict
    per_core: int


def INSTRUCTIONS(r):
    return r['instructions']


def CYCLES(r):
    """A unit's user and kernel cycles, its threads' and child processes' included."""
    return r.get('cycles')


def CPU_TIME(r):
    return r['cpuUser'] + r['cpuKernel'] if 'cpuUser' in r else None


def in_lanes(t):
    """T as lanes build it: each lane has its own main thread and kernel worker, so no unit waits for a resource."""
    for u in t.units.values():
        u.resource = None
    return t


def read(path, weigh=INSTRUCTIONS):
    """The trace in PATH (a trace.jsonl), its units weighed by `weigh`."""
    return trace([json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()], weigh)


def trace(records, weigh=INSTRUCTIONS):
    records = list(records)
    weights = [weigh(r) for r in records]
    measured = [(w, r['instructions']) for w, r in zip(weights, records) if w is not None]
    assert measured, 'no record of the trace has what its weight needs'
    scale = sum(w for w, _ in measured) / max(1, sum(n for _, n in measured))
    units, restore, per_core, charged = {}, {}, 0, set()
    for r, w in zip(records, weights):
        w = round(r['instructions'] * scale) if w is None else w
        if r['stage'] == 'restore':
            restore[r['module']] = w
        elif r.get('perCore'):
            per_core += w
            charged.add(r['unit'])
        else:
            assert r['unit'] not in units, f"unit {r['unit']} twice"
            units[r['unit']] = Unit(r['unit'], r['module'], r['stage'], w, list(r['after']), r.get('resource'))
    for u in units.values():
        u.after = [a for a in u.after if a not in charged]
        for a in u.after:
            assert a in units, f'{u.name} is after unknown unit {a}'
            units[a].successors.append(u.name)
    return Trace(units, restore, per_core)


def stock_trace(baseline, export, weigh=INSTRUCTIONS):
    """Stock Lean's trace of the modules in BASELINE (baseline.jsonl) on the import graph in EXPORT (modules.txt,
    imports.txt), its units weighed by `weigh` of their baseline rows."""
    rows = {r['module']: r for r in map(json.loads, Path(baseline).read_text().splitlines())}
    names = Path(export, 'modules.txt').read_text().splitlines()
    imports = [[names[int(t.rstrip('pam'))] for t in line.split()]
               for line in Path(export, 'imports.txt').read_text().splitlines()]
    return trace([{**{k: v for k, v in rows[m].items() if k not in ('module', 'ok')}, 'unit': f'{m}/elaborate', 'module': m,
                   'stage': 'elaborate', 'after': [f'{i}/elaborate' for i in imported if i in rows]}
                  for m, imported in zip(names, imports) if m in rows], weigh)


def ranks(t):
    """Each unit's longest instruction path to the end of the build, itself included."""
    order, seen = [], set()
    for root in t.units:
        stack = [(root, False)]
        while stack:
            name, done = stack.pop()
            if done:
                order.append(name)
            elif name not in seen:
                seen.add(name)
                stack.append((name, True))
                stack.extend((s, False) for s in t.units[name].successors if s not in seen)
    for name in order:
        u = t.units[name]
        u.rank = u.instructions + max((t.units[s].rank for s in u.successors), default=0)


def module_imports(t):
    """Each module's imports, directly or not, from its elaborate unit's dependencies on other modules' units."""
    direct = {}
    for u in t.units.values():
        if u.stage != 'elaborate':
            continue
        direct.setdefault(u.module, set()).update(t.units[a].module for a in u.after if t.units[a].module != u.module)
    closure = {}

    def close(m):
        if m not in closure:
            closure[m] = set()
            acc = set()
            for i in direct.get(m, ()):
                acc.add(i)
                acc |= close(i)
            closure[m] = acc
        return closure[m]
    for m in direct:
        close(m)
    return closure


def span(t, cores=CORES):
    """The makespan of T's list schedule on CORES cores."""
    ranks(t)
    imports = module_imports(t) if t.restore else {}
    waiting = {name: len(u.after) for name, u in t.units.items()}
    ready = [(-u.rank, name) for name, u in t.units.items() if not u.after]
    heapq.heapify(ready)
    free = list(range(cores))
    has = [set() for _ in range(cores)]
    started = [False] * cores
    held = set()
    running = []
    now = 0
    done = 0

    def cost(u, c):
        extra = 0 if started[c] else t.per_core
        if u.stage == 'elaborate' and t.restore:
            extra += sum(t.restore.get(m, 0) for m in imports.get(u.module, ()) - has[c])
        return extra

    while done < len(t.units):
        deferred = []
        while free and ready:
            rank, name = heapq.heappop(ready)
            u = t.units[name]
            if u.resource is not None and u.resource in held:
                deferred.append((rank, name))
                continue
            c = min(free, key=lambda k: (cost(u, k), k))
            free.remove(c)
            duration = u.instructions + cost(u, c)
            started[c] = True
            if u.stage == 'elaborate':
                has[c] |= imports.get(u.module, set()) | {u.module}
            if u.resource is not None:
                held.add(u.resource)
            heapq.heappush(running, (now + duration, c, name))
        for item in deferred:
            heapq.heappush(ready, item)
        assert running, 'no unit can run: the trace has a cycle'
        now, c, name = heapq.heappop(running)
        finished = [(c, name)]
        while running and running[0][0] == now:
            _, c2, n2 = heapq.heappop(running)
            finished.append((c2, n2))
        for c, name in finished:
            u = t.units[name]
            free.append(c)
            held.discard(u.resource)
            done += 1
            for s in u.successors:
                waiting[s] -= 1
                if waiting[s] == 0:
                    heapq.heappush(ready, (-t.units[s].rank, s))
    return now


def summary(t, cores=CORES):
    """(span, total instructions, critical path) of T."""
    s = span(t, cores)
    total = sum(u.instructions for u in t.units.values()) + t.per_core
    critical = max((u.rank for u in t.units.values()), default=0) + t.per_core
    return s, total, critical


if __name__ == '__main__':
    for path in sys.argv[1:]:
        s, total, critical = summary(read(path))
        print(f'{path}: {CORES}-core span {s / 1e9:,.1f} G (total {total / 1e9:,.1f} G, critical path '
              f'{critical / 1e9:,.1f} G, parallelism {total / s:.2f})')
