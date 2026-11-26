#!/usr/bin/env python3
"""attribute.py SCRIPT DEST: page-fault samples from `perf script -F comm,pid,ip,sym,dso` (SCRIPT) to DEST/samples.jsonl.gz
(per sample its comm, pid and frames, each a demangled module path) and, attributing each sample to the area of the
innermost frame that names one (AREAS: the code that asked for the memory, past the allocator and containers),
DEST/areas.txt (shares by area, per comm) and DEST/chains.txt (by the innermost three frames past allocator and
containers)."""
import collections, gzip, json, re, sys

script, dest = sys.argv[1:]


def demangle(sym):
    """A Rust v0 or legacy symbol as its identifiers joined by ::, roughly: the length-prefixed identifiers in order."""
    if not sym.startswith(('_R', '_ZN')):
        return sym
    out, i = [], 2 if sym.startswith('_R') else 3
    while i < len(sym):
        m = re.match(r'(\d+)_?', sym[i:])
        if m and int(m.group(1)) > 0:
            n, j = int(m.group(1)), i + len(m.group(0))
            ident = sym[j:j + n]
            if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', ident):
                out.append(ident)
                i = j + n
                continue
        i += 1
    return '::'.join(out) or sym


NOISE = ('mi_', '_mi_', 'alloc::', 'core::', 'hashbrown::', '__rust', '__rdl', 'memcpy', 'memset', '__memcpy', '__memset',
         'std::', 'im::', 'sized_chunks::', 'smallvec::', 'rustc_hash::', 'indexmap::', '[unknown]', 'mimalloc::')
AREAS = [  # (pattern on a frame, area); the innermost matching frame decides
    (r'^leap_kernel::', 'kernel'),
    (r'^lean_rt::region|Compactor', 'Lean regions (compaction, relocation)'),
    (r'^lean_rt::interp|^lean_rt::ir|^lean_rt::prepared', 'Lean interpreter'),
    (r'^lean_rt::prims|^lean_rt::obj', 'Lean objects (runtime)'),
    (r'^lean_rt::', 'Lean runtime other'),
    (r'::artifact|::checkpoint|::restore|::recovery|::module_data', 'imports and restore (artifacts, checkpoints)'),
    (r'::expr::|::term::|::level', 'terms (store, interning, instantiate)'),
    (r'::name::|::names', 'names'),
    (r'::meta::discr|discr_tree|::trie', 'discrimination trees and tries'),
    (r'lean_meta::handles|lean_meta::state|lean_meta::env|lean_meta::terms', 'meta-layer state and handles'),
    (r'lean_meta::', 'meta layer other'),
    (r'::parse::', 'parser'),
    (r'::info::|::records|::record', 'elaboration data (info, records)'),
    (r'::kernel::|::check', 'kernel boundary'),
    (r'::elab::|::meta::', 'elaborator'),
    (r'^leap_elab::', 'leap-elab other'),
]


def area(frames):
    for f in frames:
        for pattern, name in AREAS:
            if re.search(pattern, f):
                return name
    return 'unattributed'


samples = []
comm, pid, frames = None, None, []
def flush():
    if comm is not None:
        samples.append((comm, pid, frames))
for line in open(script, errors='replace'):
    line = line.rstrip('\n')
    if not line.strip():
        flush(); comm, pid, frames = None, None, []
    elif not line.startswith((' ', '\t')):
        flush()
        parts = line.split()
        comm, pid, frames = parts[0], parts[1] if len(parts) > 1 else '', []
    else:
        m = re.match(r'\s+[0-9a-f]+ (.*?)(\+0x[0-9a-f]+)? \((.*)\)$', line)
        if m:
            frames.append(demangle(re.sub(r'::h[0-9a-f]{16}$|17h[0-9a-f]{16}E$', '', m.group(1))))
flush()
with gzip.open(f'{dest}/samples.jsonl.gz', 'wt') as f:
    for c, p, fr in samples:
        f.write(json.dumps([c, p, fr]) + '\n')
n = len(samples)
by_area, by_comm, chains = collections.Counter(), collections.defaultdict(collections.Counter), collections.Counter()
for c, p, fr in samples:
    own = [x for x in fr if not x.startswith(NOISE)]
    a = area(own)
    by_area[a] += 1
    by_comm[c][a] += 1
    chains[(a, ' < '.join(x[-80:] for x in own[:3]))] += 1
with open(f'{dest}/areas.txt', 'w') as f:
    f.write(f'{n} samples (64 page faults each)\n')
    for a, k in by_area.most_common():
        f.write(f'{100 * k / n:6.2f}%  {a}\n')
    for c, cnt in sorted(by_comm.items(), key=lambda kv: -sum(kv[1].values())):
        t = sum(cnt.values())
        if t * 100 < n: continue
        f.write(f'\n== {c}: {100 * t / n:.1f}%\n')
        for a, k in cnt.most_common(12):
            f.write(f'{100 * k / n:6.2f}%  {a}\n')
with open(f'{dest}/chains.txt', 'w') as f:
    for (a, ch), k in chains.most_common(200):
        f.write(f'{100 * k / n:6.2f}%  [{a}] {ch}\n')
print(open(f'{dest}/areas.txt').read())
