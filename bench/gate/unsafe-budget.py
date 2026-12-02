"""bench/gate/unsafe-budget.py check BASE | lower BASE | seed: the ratchet on Rust `unsafe` in the elaborator's crates.

bench/gate/unsafe-budget.tsv holds, per Rust file under elab/ (but the generated elab/lean-rt/src/views.rs), the
number of its `unsafe` sites and of its raw-object idioms (`inc(`, `dec(`, `as O`, `.raw()`, `from_raw(`, `ctor_get(`),
in code (comments do not count): FILE, UNSAFE, IDIOMS, tab-separated. A file not in it has a budget of 0 and 0; a file at
0 and 0 leaves it. The budget is BASE's table (main's, which only the orchestrator edits, on main): a branch's own edits
to it do not count.

check: exits 1 naming each file of the working tree whose count is above its budget at BASE (land refuses the landing).
lower: writes the table as BASE's, each file's budget lowered to its count, files at 0 removed (land commits it when it
changes; budgets are never raised this way).
seed: writes the table from the working tree's counts.
"""
import re
import subprocess
import sys
from pathlib import Path

TABLE = 'bench/gate/unsafe-budget.tsv'
EXEMPT = {'elab/lean-rt/src/views.rs'}
UNSAFE = re.compile(r'\bunsafe\b')
IDIOMS = re.compile(r'\binc\(|\bdec\(|\bas O\b|\.raw\(\)|\bfrom_raw\(|\bctor_get\(')


# Comments, raw and plain string literals and character literals, matched left to right so that each starts where it
# really starts (a plain string ending in `r"` opens no raw string; `'"'` opens no string); a lifetime `'a` stays code.
LITERALS = re.compile('|'.join([r'//[^\n]*', r'/\*.*?\*/', r'(?<!\w)b?r(#*)".*?"\1', r'"(?:\\.|[^"\\])*"',
                                 r"'(?:\\.|[^'\\])'"]), re.S)


def code(text):
    """TEXT without its comments and the contents of its string and character literals."""
    return LITERALS.sub(lambda m: ' ' if m.group(0).startswith('/') else '""', text)


def counts():
    files = subprocess.run(['git', 'ls-files', '-z', 'elab/**.rs', 'elab/*.rs'], capture_output=True, text=True,
                           check=True).stdout.split('\0')
    out = {}
    for f in sorted(set(files)):
        if not f or f in EXEMPT or not Path(f).is_file():
            continue
        c = code(Path(f).read_text(errors='replace'))
        u, i = len(UNSAFE.findall(c)), len(IDIOMS.findall(c))
        if u or i:
            out[f] = (u, i)
    return out


def parse(text):
    table = {}
    for line in text.splitlines():
        if line.strip():
            f, u, i = line.split('\t')
            table[f] = (int(u), int(i))
    return table


def base(rev):
    r = subprocess.run(['git', 'show', f'{rev}:{TABLE}'], capture_output=True, text=True)
    return parse(r.stdout) if r.returncode == 0 else {}


def write(table):
    Path(TABLE).write_text(''.join(f'{f}\t{u}\t{i}\n' for f, (u, i) in sorted(table.items()) if u or i))


def main():
    mode = sys.argv[1]
    now = counts()
    if mode == 'seed':
        write(now)
        return
    budget = base(sys.argv[2])
    if mode == 'check':
        over = [(f, now[f], budget.get(f, (0, 0))) for f in sorted(now)
                if now[f][0] > budget.get(f, (0, 0))[0] or now[f][1] > budget.get(f, (0, 0))[1]]
        for f, (u, i), (bu, bi) in over:
            print(f'  {f}: {u} unsafe sites (budget {bu}), {i} raw-object idioms (budget {bi})')
        sys.exit(1 if over else 0)
    if mode == 'lower':
        write({f: (min(u, now.get(f, (0, 0))[0]), min(i, now.get(f, (0, 0))[1])) for f, (u, i) in budget.items()})
        return
    sys.exit(f'unsafe-budget.py: unknown mode {mode}')


main()
