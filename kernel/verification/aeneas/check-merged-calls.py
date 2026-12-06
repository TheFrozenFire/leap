#!/usr/bin/env python3
"""check-merged-calls.py LLBC FUNS_LEAN FUNS_EXTERNAL_TEMPLATE [ALLOW]: calls the Lean image makes fewer times than Rust.

Aeneas translates a body by symbolic execution and binds the result of a call once when the same function is called
again with the same arguments, so two calls in Rust can be one in the image. For every function body in Charon's LLBC,
count its calls per callee. For the Lean definitions Aeneas emitted for that body (the definitions whose `Source:` span
lies inside the function's and in no other function nested in it: its own definition and its loops), count the
occurrences of the callee's Lean name. A callee's Lean name is the name of the one Lean declaration (a definition in
FUNS_LEAN or an axiom in FUNS_EXTERNAL_TEMPLATE) at the callee's exact source span; callers and callees whose span is
not unique (derived impls share their type's span) are skipped. A callee called fewer times in the image than in the
LLBC is a merged call. Each is classed by its callee: `mut-receiver` (its first parameter is `&mut`), `host` (a `std`
function of a module that reaches the operating system, or an opaque kernel function), or `pure`. Prints one TSV row
per merged call and exits 1 when a `host` or `mut-receiver` call is merged and not listed in ALLOW (one
`caller<TAB>callee<TAB>reason` per line).

Control: before comparing, the check takes the first host callee that a body calls at least twice and the image calls
as often, removes one of its occurrences from the image's text, and requires the comparison to report it.
"""
import json, re, sys, collections

HOST_STD = {'fs', 'io', 'process', 'env', 'time', 'thread', 'net', 'os'}

def ident_path(name):
    out = []
    for seg in name:
        if 'Ident' in seg:
            out.append(seg['Ident'][0])
        elif 'Impl' in seg:
            out.append('{impl}')
    return out

def walk_calls(node, acc):
    if isinstance(node, dict):
        if 'Call' in node and isinstance(node['Call'], dict) and 'call' in node['Call']:
            reg = node['Call']['call'].get('func', {}).get('Regular', {}).get('kind', {})
            if 'Fun' in reg:
                acc[reg['Fun']] += 1
        for v in node.values():
            walk_calls(v, acc)
    elif isinstance(node, list):
        for v in node:
            walk_calls(v, acc)

SOURCE = re.compile(r"Source: '([^']+)', lines (\d+):(\d+)-(\d+):(\d+)")
DECL = re.compile(r"^(?:noncomputable )?(def|axiom) (\S+)", re.M)

def lean_decls(path):
    """(file, begin, end, kind, name, body) for every doc-commented Lean declaration with a source span."""
    src = open(path).read()
    starts = [m.start() for m in re.finditer(r'^/--', src, re.M)] + [len(src)]
    out = []
    for a, b in zip(starts, starts[1:]):
        block = src[a:b]
        s = SOURCE.search(block)
        d = DECL.search(block)
        if not s or not d:
            continue
        out.append((s.group(1), (int(s.group(2)), int(s.group(3))), (int(s.group(4)), int(s.group(5))),
                    d.group(1), d.group(2), block[d.end():]))
    return out

def same_file(a, b):
    return a.endswith(b) or b.endswith(a)

def within(beg, end, outer):
    return beg >= outer[1] and end <= outer[2]

def main(llbc_path, funs_path, template_path, allow_path=None):
    d = json.load(open(llbc_path))['translated']
    files = {f['id']: (f['name'].get('Local') or f['name'].get('Virtual') or json.dumps(f['name']))
             for f in d['files'] if f is not None}
    decls = {f['def_id']: f for f in d['fun_decls'] if f is not None}
    spans = {}
    for fid, f in decls.items():
        sp = f['item_meta']['span'].get('Untagged', {}).get('data')
        if sp:
            spans[fid] = (files[sp['file_id']], (sp['beg']['line'], sp['beg']['col']), (sp['end']['line'], sp['end']['col']))
    users = collections.Counter(spans.values())
    lean = lean_decls(funs_path) + lean_decls(template_path)
    by_span = collections.defaultdict(list)
    for (lf, lb, le, kind, name, body) in lean:
        by_span[(lf, lb, le)].append(name)

    def lean_name(fid):
        sp = spans.get(fid)
        if sp is None or users[sp] != 1:
            return None
        hits = [n for (lf, lb, le), ns in by_span.items() if same_file(sp[0], lf) and (lb, le) == (sp[1], sp[2])
                for n in ns]
        return hits[0] if len(hits) == 1 else None

    def lean_bodies(fid):
        sp = spans[fid]
        nested = [g for g, gs in spans.items() if g != fid and gs[0] == sp[0] and within(gs[1], gs[2], sp)]
        out = []
        for (lf, lb, le, kind, name, body) in lean:
            if kind != 'def' or not same_file(sp[0], lf) or not within(lb, le, sp):
                continue
            if any(within(lb, le, spans[g]) for g in nested):
                continue
            out.append(body)
        return out

    def classify(callee):
        path = ident_path(callee['item_meta']['name'])
        inputs = callee['signature']['inputs']
        if inputs and '"Mut"' in json.dumps(inputs[0]):
            return 'mut-receiver'
        if path and path[0] == 'std' and len(path) > 1 and path[1] in HOST_STD:
            return 'host'
        if path and path[0] == 'leap_kernel' and callee['item_meta'].get('opacity') != 'Transparent':
            return 'host'
        return 'pure'

    allowed = set()
    if allow_path:
        for line in open(allow_path):
            if line.strip() and not line.startswith('#'):
                caller, callee, _reason = line.rstrip('\n').split('\t')
                allowed.add((caller, callee))
    # every (caller, callee, kind, rust count, image text) with a repeated call and known Lean names
    sites = []
    for fid, f in decls.items():
        body = f.get('body')
        if not body or 'Structured' not in body or fid not in spans or users[spans[fid]] != 1:
            continue
        caller = lean_name(fid)
        if caller is None:
            continue
        acc = collections.Counter()
        walk_calls(body, acc)
        dups = {c: n for c, n in acc.items() if n >= 2 and c in decls}
        if not dups:
            continue
        text = '\n'.join(lean_bodies(fid))
        for cid, n in dups.items():
            name = lean_name(cid)
            if name is not None:
                sites.append((caller, name, classify(decls[cid]), n, text))

    def occurrences(name, text):
        return list(re.finditer(r'(?<![\w.])' + re.escape(name) + r'(?![\w.])', text))

    def merged(caller, name, n, text):
        return len(occurrences(name, text)) < n

    control = next(((c, nm, n, t) for (c, nm, k, n, t) in sites if k == 'host' and not merged(c, nm, n, t)), None)
    if control is None:
        print('control: no host callee is called twice in one body, so the comparison cannot be checked', file=sys.stderr)
        return 2
    c, nm, n, t = control
    hit = occurrences(nm, t)[0]
    if not merged(c, nm, n, t[:hit.start()] + t[hit.end():]):
        print(f'control: removing one {nm} from {c} was not reported', file=sys.stderr)
        return 2
    print(f'control: removing one {nm} from {c} ({n} calls) is reported', file=sys.stderr)

    rows, failing = [], 0
    for (caller, name, kind, n, text) in sites:
        if merged(caller, name, n, text):
            rows.append((kind, caller, name, n, len(occurrences(name, text))))
            if kind != 'pure' and (caller, name) not in allowed:
                failing += 1
    print('kind\tcaller\tcallee\trust_calls\tlean_calls')
    for r in sorted(rows):
        print('\t'.join(map(str, r)))
    return 1 if failing else 0

if __name__ == '__main__':
    sys.exit(main(*sys.argv[1:5]))
