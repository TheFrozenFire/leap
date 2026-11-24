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

A span can also weigh units by the trace's diagnostics instead of their user instructions (METRICS: user and kernel
instructions, or user and kernel cycles), for comparing models of the speed number with wall time; a unit without
diagnostics (native compiles in child processes, startup, restores) counts its instructions scaled by the trace's
diagnostics per instruction.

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


METRICS = {
    'instructions': lambda r: r['instructions'],
    'instructions with kernel': lambda r: r['instructions'] + r['instructionsKernel'],
    'cycles': lambda r: r['cyclesUser'] + r['cyclesKernel'],
}


def read(path, metric='instructions'):
    """The trace in PATH (a trace.jsonl), its units weighed by METRICS[metric]."""
    return trace([json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()], metric)


def trace(records, metric='instructions'):
    records = list(records)
    weigh = METRICS[metric]
    measured = [r for r in records if 'cyclesUser' in r]
    assert metric == 'instructions' or measured, f'no unit of the trace has the diagnostics {metric} needs'
    scale = sum(map(weigh, measured)) / max(1, sum(r['instructions'] for r in measured)) if metric != 'instructions' else 1
    weight = lambda r: weigh(r) if metric == 'instructions' or 'cyclesUser' in r else round(r['instructions'] * scale)
    units, restore, per_core, charged = {}, {}, 0, set()
    for r in records:
        if r['stage'] == 'restore':
            restore[r['module']] = weight(r)
        elif r.get('perCore'):
            per_core += weight(r)
            charged.add(r['unit'])
        else:
            assert r['unit'] not in units, f"unit {r['unit']} twice"
            units[r['unit']] = Unit(r['unit'], r['module'], r['stage'], weight(r), list(r['after']),
                                    r.get('resource'))
    for u in units.values():
        u.after = [a for a in u.after if a not in charged]
        for a in u.after:
            assert a in units, f'{u.name} is after unknown unit {a}'
            units[a].successors.append(u.name)
    return Trace(units, restore, per_core)


def stock_trace(baseline, export, metric='instructions'):
    """Stock Lean's trace of the modules in BASELINE (baseline.jsonl) on the import graph in EXPORT (modules.txt,
    imports.txt), its units weighed by METRICS[metric]."""
    rows = {r['module']: r for r in map(json.loads, Path(baseline).read_text().splitlines())}
    names = Path(export, 'modules.txt').read_text().splitlines()
    imports = [[names[int(t.rstrip('pam'))] for t in line.split()]
               for line in Path(export, 'imports.txt').read_text().splitlines()]
    return trace([{**{k: v for k, v in rows[m].items() if k not in ('module', 'ok')}, 'unit': f'{m}/elaborate', 'module': m,
                   'stage': 'elaborate', 'after': [f'{i}/elaborate' for i in imported if i in rows]}
                  for m, imported in zip(names, imports) if m in rows], metric)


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
