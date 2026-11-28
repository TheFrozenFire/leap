#!/usr/bin/env python3
"""select.py: the CI's contents, chosen from the failure history: its Mathlib shards (bench/gate/mathlib-K.txt, the
modules each builds with their import closures, and bench/gate/workspace-K.txt, the project workspace it builds in, whose
representatives it adds), its Lean core slice (core-roots.txt, Init and Std's; lean-roots.txt,
Lean and Lake's, over them) and its Lean tests (tests.txt), and bench/gate/causes.json: per part, each historical
failure cause, what represents it, and the coverage the CI records.

A cause is a failure signature: a module's own failure (it failed, or built incompatible with stock on its own
imports) in any run on record (the closure check and its bisections, the dependency lane's parts, the cold Mathlib
parity runs), as its first line reads with names and numbers left out. Each shard, up to BUDGET G instructions of its
modules' builds (the newest all-of-Mathlib part's counts), takes the cause whose cheapest module adds the least to its
closure, until none fits; a cause one of its modules covers already costs nothing. Rerun it when the history grows (a
failure the nightly found and the CI missed)."""
import glob, json, re, sys
from pathlib import Path

S = Path.home() / 'code/leap-scratch'
HERE = Path(__file__).resolve().parent
SHARDS, BUDGET = 3, 8000
# The core and test parts share a gate VM's ~15 minutes: the core slice at Init and Std's ~2.8 G/s, the tests at the suite's ~2.9 G/s
# per shard (of two).
CORE_BUDGET, TESTS_BUDGET = 1800, 2400
# Each Mathlib shard builds in one project's workspace (they pin the same Mathlib), with that project's own modules
# beside: the representatives of its failure causes in validation's file builds, up to PROJECT_BUDGET G more, and for
# Clean the Lean package worker's subset (no history yet). A workspace's modules are those its stock export lists
# (verif-elab/REFERENCE-env, the comparison's reference); CompPoly's are its copy in CompStark's packages.
WORKSPACES = {1: ('aeneas-lib/backends/lean', 'aeneas', ['aeneas']), 2: ('projects/CompStark', 'compstark', ['compstark', 'comppoly']),
              3: ('projects/Clean', 'clean', ['clean'])}
CHECKOUTS = {'comppoly': S / 'projects/CompStark/.lake/packages/CompPoly', 'compstark': S / 'projects/CompStark',
             'aeneas': S / 'aeneas-lib/backends/lean', 'clean': S / 'projects/Clean'}
CLEAN_ROOTS = ['Clean.Utils.FieldDomainParams', 'Clean.Halo2.Compiler.CompiledCopies', 'Clean.Utils.Tactics.ComputableWitnesses',
               'Clean.Halo2.Tactics.CircuitProofStart', 'Clean.Gadgets.BLAKE3.FinalStateUpdate', 'Clean.Halo2.Keygen.Pdqsort',
               'Clean.Utils.Vector']
PROJECT_BUDGET = 3000


def mathlib_graph():
    names = (S / 'snap/mathlib/modules.txt').read_text().split()
    imports = [[int(re.match(r'\d+', t).group()) for t in line.split()]
               for line in (S / 'snap/mathlib/imports.txt').read_text().splitlines()]
    return names, {m: i for i, m in enumerate(names)}, imports


def rows(path):
    for line in open(path):
        try:
            yield json.loads(line)
        except json.JSONDecodeError:
            pass


def signature(r):
    text = r.get('reason') if r.get('status') == 'failed' else r.get('firstDifference')
    if text and not isinstance(text, str):
        text = json.dumps(text, sort_keys=True)
    text = text.splitlines()[0] if text else ''
    text = re.sub(r'`[^`]*`', '`_`', text)
    text = re.sub(r'"[^"]*"', '"_"', text)
    text = re.sub(r'\b[\w.]*\.[\w.]+\b', 'X', text)
    return f"{r.get('status')}|{re.sub(r'[0-9]+', 'N', text)[:70]}"


def history(index):
    files = [*glob.glob(f'{S}/mathlib-check/*/mathlib/status.jsonl'), *glob.glob(f'{S}/mathlib-check/*/bisect/*/mathlib/status.jsonl'),
             *glob.glob(f'{S}/validate-deps/*/mathlib/status.jsonl'), *glob.glob(f'{S}/validate-deps/*/mathlib-all/status.jsonl'),
             *glob.glob(f'{S}/core-dev/mathlib-cold-parity-*/comparison/status.jsonl'),
             *glob.glob(f'{S}/core-dev/mathlib-cold-parity-*/build/status.jsonl')]
    causes = {}
    for f in files:
        for r in rows(f):
            m = r.get('module') or ''
            own = r.get('status') == 'failed' or (r.get('status') in ('built', None) and r.get('compatible') is False
                                                  and not r.get('onStandIns'))
            if m.startswith('Mathlib') and m in index and own:
                causes.setdefault(signature(r), set()).add(m)
    return causes


def costs():
    newest = max(glob.glob(f'{S}/validate-deps/*/mathlib-all/status.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    work = {}
    for r in rows(newest):
        i = r.get('instructions') or {}
        work[r['module']] = i.get('total', 0) / 1e9 if isinstance(i, dict) else 0
    return work


def core_graph():
    """Init, Std, Lean and Lake's modules and imports, from the published set of our own build of Lean core (deps/ours):
    each artifact's header names its direct imports."""
    import struct
    ours = S / 'deps/ours'
    graph = {}
    for line in (ours / 'modules.txt').read_text().splitlines():
        module, digest = line.split(' ')
        b = (ours / 'artifacts' / f'{digest}.leap').read_bytes()[:1 << 16]

        def text(at):
            n = struct.unpack_from('<I', b, at)[0]
            end = at + 4 + n
            return b[at + 4:end].decode(), end + (-end % 8)
        name, at = text(64)
        count = struct.unpack_from('<I', b, at)[0]
        at += 4
        direct = []
        for _ in range(count):
            at += 4
            d, at = text(at)
            direct.append(d)
        graph[name] = direct
    return graph


def pick(causes, cost, closure, budget):
    """Causes covered within BUDGET: the cheapest addition first, a cause one of its members covers already free."""
    left, chosen, built, total, roots = set(causes), {}, set(), 0.0, []
    while True:
        best = None
        for c in left:
            for m in causes[c]:
                add = sum(cost.get(x, 0) for x in closure(m) - built)
                if total + add <= budget and (best is None or (add, m) < best[:2]):
                    best = (add, m, c)
        if best is None:
            return roots, chosen, left, built, total
        add, m, c = best
        built |= closure(m)
        total += add
        roots.append(m)
        for c2 in list(left):
            if causes[c2] & built:
                chosen[c2] = min(causes[c2] & built)
                left.discard(c2)


def core_part():
    graph = core_graph()
    memo = {}

    def closure(m):
        if m not in memo:
            seen, stack = set(), [m]
            while stack:
                x = stack.pop()
                if x not in seen and x in graph:
                    seen.add(x)
                    stack.extend(graph[x])
            memo[m] = frozenset(seen)
        return memo[m]
    newest = max(glob.glob(f'{S}/validate-deps/*/lean/status.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    cost = {}
    for f in (newest, str(Path(newest).parent.parent / 'core/status.jsonl')):
        for r in rows(f):
            i = r.get('instructions') or {}
            cost[r['module']] = i.get('total', 0) / 1e9 if isinstance(i, dict) else 0
    causes = {}
    files = [*glob.glob(f'{S}/validate-deps/*/core/status.jsonl'), *glob.glob(f'{S}/validate-deps/*/lean/status.jsonl'),
             *glob.glob(f'{S}/mathlib-check/*/core/status.jsonl')]
    for f in files:
        for r in rows(f):
            m = r.get('module') or ''
            if m not in graph:
                continue
            if r.get('status') == 'failed' or (r.get('status') == 'built' and r.get('compatible') is False and not r.get('onStandIns')):
                causes.setdefault(signature(r), set()).add(m)
            if r.get('irCompatible') is False:
                causes.setdefault('ir|' + signature({'status': 'built', 'firstDifference': r.get('irDifference')}), set()).add(m)
    roots, chosen, left, built, total = pick(causes, cost, closure, CORE_BUDGET)
    core = sorted(m for m in built if m.split('.')[0] in ('Init', 'Std'))
    lean = sorted(m for m in roots if m.split('.')[0] not in ('Init', 'Std'))
    (HERE / 'core-roots.txt').write_text(''.join(m + '\n' for m in core))
    (HERE / 'lean-roots.txt').write_text(''.join(m + '\n' for m in lean))
    print(f'core: {len(chosen)}/{len(causes)} causes, {len(core)} Init/Std and {len(lean)} Lean/Lake roots, {total:.0f} G', file=sys.stderr)
    return {'causes': len(causes), 'covered': len(chosen), 'chosen': dict(sorted(chosen.items())), 'missed': sorted(left)}


def tests_part():
    """The Lean tests: each failure cause of a test in any run (lean-tests/runs/RUN/ours-K.jsonl), its cheapest test."""
    sys.path.insert(0, str(HERE.parent / 'lean-tests'))
    import run
    newest = max(glob.glob(f'{S}/lean-tests/runs/*/ours-0.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    cost = {}
    for f in glob.glob(str(Path(newest).parent / 'ours-*.jsonl')):
        for r in rows(f):
            cost[run.test_rel(r['dir'], r['name'])] = (r.get('instructions') or 0) / 1e9
    causes = {}
    for f in glob.glob(f'{S}/lean-tests/runs/*/ours-*.jsonl'):
        for r in rows(f):
            test = run.test_rel(r['dir'], r['name'])
            if not r.get('pass') and test in cost:
                causes.setdefault(signature(r), set()).add(test)
    roots, chosen, left, built, total = pick(causes, cost, lambda t: frozenset([t]), TESTS_BUDGET)
    # The two shards (run.py build K/2 takes every second test of the list) balanced by cost: the costliest first, each
    # to the lighter shard, then interleaved.
    shards, loads = [[], []], [0.0, 0.0]
    for t in sorted(roots, key=lambda t: -cost.get(t, 0)):
        k = loads.index(min(loads))
        shards[k].append(t)
        loads[k] += cost.get(t, 0)
    order = [t for pair in zip(*shards) for t in pair] + shards[0][len(shards[1]):] + shards[1][len(shards[0]):]
    (HERE / 'tests.txt').write_text(''.join(t + '\n' for t in order))
    print(f'tests: shards {loads[0]:.0f} G and {loads[1]:.0f} G', file=sys.stderr)
    print(f'tests: {len(chosen)}/{len(causes)} causes, {len(roots)} tests, {total:.0f} G', file=sys.stderr)
    return {'causes': len(causes), 'covered': len(chosen), 'chosen': dict(sorted(chosen.items())), 'missed': sorted(left)}


def env_graph(reference):
    """A workspace's modules and imports as its stock export lists them (verif-elab/REFERENCE-env/modules)."""
    d = S / 'verif-elab' / f'{reference}-env/modules'
    names = (d / 'modules.txt').read_text().split()
    graph = {}
    for m, line in zip(names, (d / 'imports.txt').read_text().splitlines()):
        graph[m] = [names[int(re.match(r'\d+', t).group())] for t in line.split()]
    return graph


def own(project, module):
    return (CHECKOUTS[project] / (module.replace('.', '/') + '.lean')).is_file()


def project_causes(project, graph):
    """A project's own modules' failure causes in validation's file builds (validate/RUN/files/P/status.jsonl), and
    each module's instructions in the newest of them."""
    files = sorted(glob.glob(f'{S}/validate/*/files/{project}/status.jsonl'), key=lambda p: Path(p).stat().st_mtime)
    causes, cost = {}, {}
    for f in files:
        for r in rows(f):
            m = r.get('module') or ''
            if m in graph and own(project, m) and (r.get('status') == 'failed' or (r.get('status') == 'built' and r.get('compatible') is False
                                                                     and not r.get('onStandIns'))):
                causes.setdefault(signature(r), set()).add(m)
    for r in rows(files[-1]) if files else []:
        i = r.get('instructions') or {}
        cost[r['module']] = sum(v for k, v in i.items() if k in ('load', 'parse', 'elaborate', 'compile', 'check', 'write')) / 1e9 if isinstance(i, dict) else 0
    return causes, cost


def main():
    names, index, imports = mathlib_graph()
    work = costs()
    causes = history(index)
    memo = {}

    def closure(m):
        if m not in memo:
            seen, stack = set(), [index[m]]
            while stack:
                i = stack.pop()
                if i not in seen:
                    seen.add(i)
                    stack.extend(imports[i])
            memo[m] = frozenset(names[i] for i in seen)
        return memo[m]

    left, chosen, shards = set(causes), {}, []
    for k in range(SHARDS):
        built, roots, total = set(), [], 0.0
        while True:
            best = None
            for c in left:
                for m in causes[c]:
                    add = sum(work.get(x, 0) for x in closure(m) - built)
                    if total + add <= BUDGET and (best is None or (add, m) < best[:2]):
                        best = (add, m, c)
            if best is None:
                break
            add, m, c = best
            built |= closure(m)
            total += add
            roots.append(m)
            for c2 in list(left):
                covering = causes[c2] & built
                if covering:
                    chosen[c2] = {'module': min(covering), 'shard': k + 1}
                    left.discard(c2)
        shards.append((roots, built))
        print(f'shard {k + 1}: {len(roots)} Mathlib roots, {len(built)} modules, {total:.0f} G', file=sys.stderr)
    mathlib = {'causes': len(causes), 'covered': len(chosen), 'chosen': dict(sorted(chosen.items())), 'missed': sorted(left)}
    print(f'mathlib: {len(chosen)}/{len(causes)} causes covered', file=sys.stderr)
    parts = {'mathlib': mathlib}
    for k, (roots, built) in enumerate(shards, 1):
        workspace, reference, projects = WORKSPACES[k]
        graph = env_graph(reference)
        extra = list(CLEAN_ROOTS) if 'clean' in projects else []
        assert set(extra) <= set(graph), set(extra) - set(graph)
        for project in projects:
            if project == 'clean':
                continue
            pmemo = {}

            def pclosure(m):
                if m not in pmemo:
                    seen, stack = set(), [m]
                    while stack:
                        x = stack.pop()
                        if x not in seen and x in graph:
                            seen.add(x)
                            stack.extend(graph[x])
                    pmemo[m] = frozenset(seen)
                return pmemo[m]
            pcauses, pcost = project_causes(project, graph)
            pcost = {**work, **pcost}
            proots, pchosen, pleft, pbuilt, ptotal = pick(pcauses, pcost, lambda m: pclosure(m) - built, PROJECT_BUDGET)
            extra += proots
            built = built | pbuilt
            parts[project] = {'causes': len(pcauses), 'covered': len(pchosen), 'chosen': dict(sorted(pchosen.items())),
                              'missed': sorted(pleft)}
            print(f'{project} (shard {k}): {len(pchosen)}/{len(pcauses)} causes, {len(proots)} roots, {ptotal:.0f} G', file=sys.stderr)
        (HERE / f'mathlib-{k}.txt').write_text(''.join(m + '\n' for m in sorted(roots) + sorted(set(extra))))
        (HERE / f'workspace-{k}.txt').write_text(workspace + '\n')
    parts['core'] = core_part()
    parts['tests'] = tests_part()
    (HERE / 'causes.json').write_text(json.dumps({**parts, 'covered': sum(p['covered'] for p in parts.values()),
                                                  'causes': sum(p['causes'] for p in parts.values())}, indent=1) + '\n')


if __name__ == '__main__':
    main()
