"""Compare the 8-core span (span.py) and peak memory of guard closures and full projects. A guard closure's memory is
its elaborator's own peak anonymous memory and, separately, its kernel worker's (the cgroup's peak, their sum at one
instant, varies with how the two overlap); a full project's is its build cgroup's peak. Per-module instructions and
peak PSS are diagnostics, and what stock-cost trailers name."""
from dataclasses import dataclass
import json
import subprocess
from pathlib import Path

import span

# Relative and absolute bounds of a closure's or project's metric, in percent and the metric's native unit.
LIMITS = {
    'span': (1, 1_000_000),
    'memory': (3, 16 * 1024 * 1024),
    'kernel memory': (10, 32 * 1024 * 1024),
}
PROJECT_SPAN = 'project-span'
PROJECT_MEMORY = 'project-memory'
PROJECT_METRIC = {PROJECT_SPAN: 'span', PROJECT_MEMORY: 'memory'}
PERFORMANCE_ITEMS = {*LIMITS, *PROJECT_METRIC}
# Per-module metrics, for diagnostics and stock-cost trailers.
MODULE_METRICS = ('instructions', 'memory')


@dataclass(frozen=True)
class Change:
    metric: str
    project: str
    module: str | None
    before: int
    after: int
    allowed: int = 0

    @property
    def item(self):
        return f'{self.metric} {self.scope}'

    @property
    def scope(self):
        return f'{self.project} {self.module}' if self.module else self.project

    @property
    def increase(self):
        return self.after - self.before

    def report(self):
        unit = {'instructions': 'instructions', 'span': f'instructions of {span.CORES}-core span',
                PROJECT_SPAN: f'instructions of {span.CORES}-core span', 'kernel memory': 'bytes kernel worker peak memory',
                }.get(self.metric, 'bytes elaborator peak memory' if self.metric == 'memory' and not self.module else 'bytes peak memory')
        credit = f', {self.allowed:,} justified' if self.allowed else ''
        return f'{self.scope}: {self.increase:+,} {unit} ({self.before:,} → {self.after:,}, {100 * self.increase / self.before:+.2f}%{credit})'


def own(row):
    return row['status'] == 'built' and row.get('compatible', False) and not row['onStandIns']


def files(out):
    return {path.parent.name: {row['module']: row for line in path.read_text().splitlines()
                               for row in (json.loads(line),)}
            for path in (out / 'files').glob('*/status.jsonl')}


def measurement(row, metric):
    record, key = ('instructions', 'total') if metric == 'instructions' else ('memory', 'peakPss')
    value = row.get(record, {}).get(key)
    return value if type(value) is int and value > 0 else None


def compare(before, after, projects):
    """Yield measured changes, including small or negative ones."""
    for project in sorted(projects & before.keys() & after.keys()):
        a, b = before[project], after[project]
        for module in sorted(a.keys() & b.keys()):
            if not (own(a[module]) and own(b[module])):
                continue
            for metric in MODULE_METRICS:
                old, new = measurement(a[module], metric), measurement(b[module], metric)
                if old is not None and new is not None:
                    yield Change(metric, project, module, old, new)


def stock_allowance(change, costs):
    bound, _ = costs.get(change.item, (0, ''))
    return min(max(0, change.increase), bound)


def build_span(directory):
    """A build's 8-core span in lanes, from its trace.jsonl: a one-lane build's trace has the same units as a lanes
    build's, in one order whatever runs together. None when the build's hardware counters were time-shared
    (memory.json), which undercounts."""
    path, memory = directory / 'trace.jsonl', directory / 'memory.json'
    if not path.is_file() or memory.is_file() and json.loads(memory.read_text()).get('countersTimeShared'):
        return None
    return span.span(span.in_lanes(span.read(path)))


def peak(directory, key):
    """A build's peak memory under `key` of its memory.json (validate-part.sh's file_build, sampled every 10 ms):
    `peakCgroup`, its cgroup's peak anonymous memory, or `peakElaborator` or `peakKernelWorker`, that process's own."""
    path = directory / 'memory.json'
    value = json.loads(path.read_text()).get(key) if path.is_file() else None
    return value if type(value) is int and value > 0 else None


def peak_module(directory):
    """The module the build was at when its cgroup's peak was reached (memory-samples.jsonl's row at that time)."""
    memory, samples = directory / 'memory.json', directory / 'memory-samples.jsonl'
    when = json.loads(memory.read_text()).get('peakCgroupMillis') if memory.is_file() else None
    if when is None or not samples.is_file():
        return None
    module = None
    for line in samples.read_text().splitlines():
        sample = json.loads(line)
        if sample['elapsedMillis'] > when:
            break
        module = sample['module']
    return module


def peak_allowance(directory, allowances):
    """The part of the peak the named modules' allowances discount, from the build's samples of its process tree's
    PSS (the cgroup's peak has no modules): how much lower the sampled peak is when each sample is discounted by its
    module's allowance, another module's sample setting the adjusted peak included."""
    path = directory / 'memory-samples.jsonl'
    if not any(allowances.values()) or not path.is_file():
        return 0
    observed = adjusted = 0
    for line in path.read_text().splitlines():
        sample = json.loads(line)
        pss = sample['pss']
        if pss is not None:
            observed = max(observed, pss)
            adjusted = max(adjusted, pss - allowances.get(sample['module'], 0))
    return observed - adjusted


def project_changes(before_dir, after_dir, projects, costs):
    before, after = files(before_dir), files(after_dir)
    for project in sorted(projects & before.keys() & after.keys()):
        a, b = before[project], after[project]
        if not a or a.keys() != b.keys() or not all(own(a[m]) and own(b[m]) for m in a):
            continue
        modules = list(compare(before, after, {project}))
        old, new = build_span(before_dir / 'files' / project), build_span(after_dir / 'files' / project)
        if old is not None and new is not None:
            yield Change('span', project, None, old, new, span_allowance(modules, costs, new - old))

        before_peak = peak(before_dir / 'files' / project, 'peakElaborator')
        directory = after_dir / 'files' / project
        after_peak = peak(directory, 'peakElaborator')
        if before_peak is not None and after_peak is not None:
            bound, _ = costs.get(memory_trade(project), (0, ''))
            if after_peak <= bound:
                allowed = max(0, after_peak - before_peak)
            else:
                allowances = {c.module: stock_allowance(c, costs) for c in modules if c.metric == 'memory'}
                allowed = peak_allowance(directory, allowances)
            yield Change('memory', project, None, before_peak, after_peak, allowed)
        old, new = peak(before_dir / 'files' / project, 'peakKernelWorker'), peak(directory, 'peakKernelWorker')
        if old is not None and new is not None:
            yield Change('kernel memory', project, None, old, new)


def span_allowance(modules, costs, increase):
    """The part of a span's increase that the modules' instruction stock costs justify: a module's extra instructions
    lengthen the span by at most their number."""
    return min(max(0, increase), sum(stock_allowance(c, costs) for c in modules if c.metric == 'instructions'))


def full_changes(before_dir, after_dir, projects, costs):
    """Compare complete builds of the same cohort, including projects with incompatible modules: their span and peak
    memory."""
    before, after = files(before_dir), files(after_dir)
    for project in sorted(projects & before.keys() & after.keys()):
        a, b = before[project], after[project]
        if not a or a.keys() != b.keys() or lanes(before_dir, project) != lanes(after_dir, project):
            continue
        modules = list(compare(before, after, {project}))
        directory = after_dir / 'files' / project
        old, new = build_span(before_dir / 'files' / project), build_span(directory)
        if old is not None and new is not None:
            yield Change(PROJECT_SPAN, project, None, old, new, span_allowance(modules, costs, new - old))
        old, new = peak(before_dir / 'files' / project, 'peakCgroup'), peak(directory, 'peakCgroup')
        if old is not None and new is not None:
            allowances = {c.module: stock_allowance(c, costs) for c in modules if c.metric == 'memory'}
            yield Change(PROJECT_MEMORY, project, None, old, new, peak_allowance(directory, allowances))


def regression(change):
    percent, floor = LIMITS[PROJECT_METRIC.get(change.metric, change.metric)]
    increase = change.increase - change.allowed
    return increase > floor and 100 * increase > change.before * percent


def lanes(directory, project):
    """How many lanes built a project in a measurement directory: 0 for a one-lane build. Builds in different numbers
    of lanes do not compare: each module's work and the peak memory depend on them."""
    return sum(p.is_dir() for p in (directory / 'files' / project / 'lanes').glob('[0-9]*'))


def gate_override(repo, base, head):
    """The reason a landing's commits give in a `Gate-Override: REASON` trailer for skipping the span and memory
    thresholds, or None."""
    messages = subprocess.check_output(['git', '-C', str(repo), 'log', '-z', '--format=%B', f'{base}..{head}'], text=True)
    for message in messages.split('\0'):
        if 'Gate-Override:' not in message:
            continue
        trailers = subprocess.check_output(['git', 'interpret-trailers', '--parse'], input=message, text=True)
        for line in trailers.splitlines():
            if line.startswith('Gate-Override: '):
                return line.removeprefix('Gate-Override: ').strip()
    return None


def memory_trade(project):
    """The key of a project's memory trade in stock_costs."""
    return f'memory-trade {project}'


def stock_costs(repo, base, head):
    """Read the costs commits introduced by a landing accept: bounded, module-specific stock costs
    (`Stock-Cost: PROJECT MODULE METRIC MAX_EXTRA REASON`), and memory trades (`Memory-Trade: PROJECT MAX_PEAK REASON`),
    which accept a project's closure peak up to MAX_PEAK bytes for what REASON says the memory buys."""
    messages = subprocess.check_output(['git', '-C', str(repo), 'log', '-z', '--format=%B', f'{base}..{head}'], text=True)
    costs = {}
    for message in messages.split('\0'):
        if not message:
            continue
        if 'Stock-Cost:' not in message and 'Memory-Trade:' not in message:
            continue
        trailers = subprocess.check_output(['git', 'interpret-trailers', '--parse'], input=message, text=True)
        for line in trailers.splitlines():
            if line.startswith('Memory-Trade: '):
                fields = line.removeprefix('Memory-Trade: ').split(maxsplit=2)
                if len(fields) != 3 or not fields[1].isascii() or not fields[1].isdecimal() or int(fields[1]) <= 0:
                    raise ValueError(f'invalid memory trade trailer: {line}')
                project, amount, reason = fields
                if int(amount) > costs.get(memory_trade(project), (0, ''))[0]:
                    costs[memory_trade(project)] = (int(amount), reason)
                continue
            if not line.startswith('Stock-Cost: '):
                continue
            fields = line.removeprefix('Stock-Cost: ').split(maxsplit=4)
            if len(fields) != 5:
                raise ValueError(f'invalid stock cost trailer: {line}')
            project, module, metric, amount, reason = fields
            if metric not in MODULE_METRICS or not amount.isascii() or not amount.isdecimal() or int(amount) <= 0:
                raise ValueError(f'invalid stock cost trailer: {line}')
            key = f'{metric} {project} {module}'
            bound = int(amount)
            if bound > costs.get(key, (0, ''))[0]:
                costs[key] = (bound, reason)
    return costs


def cpu_settings(out):
    path = out / 'cpus.txt'
    return dict(line.split(' ', 1) for line in path.read_text().splitlines() if ' ' in line) if path.exists() else {}


def comparable_projects(before, after):
    a, b = cpu_settings(before), cpu_settings(after)
    if any(not a.get(field) or a[field] != b.get(field) for field in ('performance-suite', 'native')):
        return set()
    return {part.removeprefix('perf-') for part, cpu in a.items()
            if part.startswith('perf-') and cpu and not cpu.startswith(',') and b.get(part) == cpu}


def full_projects(before, after):
    """Complete full-project parts and whether they used the same CPU model and VM size, of two runs that measured the
    same way (the same performance suite: validate-part.sh and its memory sampler)."""
    a, b = cpu_settings(before), cpu_settings(after)
    if any(not a.get(field) or a[field] != b.get(field) for field in ('target', 'native', 'performance-suite')):
        return {}
    completed = []
    for run in (before, after):
        path = run / 'complete.txt'
        completed.append(set(path.read_text().split()) if path.is_file() else set())
    return {part.removeprefix('files-'): a[part] == b[part]
            for part in sorted(completed[0] & completed[1])
            if part.startswith('files-') and a.get(part) and b.get(part)
            and not (a[part].startswith(',') or b[part].startswith(','))}
