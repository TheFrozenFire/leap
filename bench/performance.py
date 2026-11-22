"""Compare total module instructions and simultaneous build-process PSS."""
from dataclasses import dataclass
import json
import subprocess
from pathlib import Path

# Relative and absolute bounds in percent and the metric's native unit.
LIMITS = {
    'instructions': (1, 1_000_000),
    'memory': (3, 16 * 1024 * 1024),
}


@dataclass(frozen=True)
class Change:
    metric: str
    project: str
    module: str
    before: int
    after: int

    @property
    def item(self):
        return f'{self.metric} {self.project} {self.module}'

    @property
    def increase(self):
        return self.after - self.before

    def report(self):
        unit = 'instructions' if self.metric == 'instructions' else 'bytes peak PSS'
        return f'{self.project} {self.module}: +{self.increase:,} {unit} ({self.before:,} → {self.after:,}, +{100 * self.increase / self.before:.2f}%)'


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
            for metric in LIMITS:
                old, new = measurement(a[module], metric), measurement(b[module], metric)
                if old is not None and new is not None:
                    yield Change(metric, project, module, old, new)


def regression(change):
    percent, floor = LIMITS[change.metric]
    return change.increase > floor and 100 * change.increase > change.before * percent


def stock_costs(repo, base, head):
    """Read bounded, module-specific stock costs from commits introduced by a landing."""
    messages = subprocess.check_output(['git', '-C', str(repo), 'log', '-z', '--format=%B', f'{base}..{head}'], text=True)
    costs = {}
    for message in messages.split('\0'):
        if not message:
            continue
        if 'Stock-Cost:' not in message:
            continue
        trailers = subprocess.check_output(['git', 'interpret-trailers', '--parse'], input=message, text=True)
        for line in trailers.splitlines():
            if not line.startswith('Stock-Cost: '):
                continue
            fields = line.removeprefix('Stock-Cost: ').split(maxsplit=4)
            if len(fields) != 5:
                raise ValueError(f'invalid stock cost trailer: {line}')
            project, module, metric, amount, reason = fields
            if metric not in LIMITS or not amount.isascii() or not amount.isdecimal() or int(amount) <= 0:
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
