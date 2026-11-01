#!/usr/bin/env python3
"""Extract reference *data* for native reductions from the supplied Lean export.

The full transitive defining packages are pinned, not merely operation names or
hashes. This script never reads any checker source.
"""
from generate_witnesses import ROOT, trim
import json
import argparse
from pathlib import Path
parser = argparse.ArgumentParser()
parser.add_argument("--corpus", choices=["init", "std", "mathlib", "cslib"], default="init")
parser.add_argument("--output", type=Path)
args = parser.parse_args()
source_path = ROOT / "resources/arena/_build/tests" / (args.corpus + ".ndjson")


roots = {'Nat.' + op for op in ['add', 'sub', 'mul', 'pow', 'div', 'mod', 'gcd', 'beq', 'ble', 'land', 'lor', 'xor', 'shiftLeft', 'shiftRight']}
rows, names, exprs, decls = [], {0: ''}, {}, {}
found_roots = set()
with source_path.open() as source:
    for line in source:
        row = json.loads(line)
        if 'in' in row:
            rec = row.get('str', row.get('num'))
            names[row['in']] = names[rec['pre']] + ('.' if rec['pre'] else '') + str(rec.get('str', rec.get('i')))
            rows.append(row)
        elif 'ie' in row:
            exprs[row['ie']] = row
            rows.append(row)
        elif 'il' in row or 'meta' in row:
            rows.append(row)
        elif 'inductive' in row:
            for entries in row['inductive'].values():
                for rec in entries:
                    decls[rec['name']] = row
        else:
            for key in ['def', 'opaque', 'thm', 'axiom', 'quot']:
                if key in row:
                    decls[row[key]['name']] = row
                    if names[row[key]['name']] in roots:
                        found_roots.add(names[row[key]['name']])
        if roots <= found_roots:
            break

name_ids = {name: idx for idx, name in names.items()}
seen_exprs, needed_decls = set(), set()
def expression(idx):
    if idx in seen_exprs:
        return
    seen_exprs.add(idx)
    row = exprs[idx]
    if 'const' in row:
        declaration(row['const']['name'])
    elif 'app' in row:
        for key in ['fn', 'arg']:
            expression(row['app'][key])
    elif 'lam' in row or 'forallE' in row:
        rec = row.get('lam', row.get('forallE'))
        expression(rec['type']); expression(rec['body'])
    elif 'letE' in row:
        for key in ['type', 'value', 'body']:
            expression(row['letE'][key])
    elif 'proj' in row:
        declaration(row['proj']['typeName']); expression(row['proj']['struct'])
    elif 'mdata' in row:
        expression(row['mdata']['expr'])
    elif 'natVal' in row:
        declaration(name_ids['Nat'])
    elif 'strVal' in row:
        raise RuntimeError('String literal in arithmetic reference')

def declaration(idx):
    if idx in needed_decls:
        return
    group = decls[idx]
    if 'inductive' in group:
        members = [rec for entries in group['inductive'].values() for rec in entries]
    else:
        members = list(group.values())
    needed_decls.update(rec['name'] for rec in members)
    for rec in members:
        expression(rec['type'])
        if 'value' in rec:
            expression(rec['value'])
        for rule in rec.get('rules', []):
            expression(rule['rhs'])

for name in sorted(roots):
    declaration(name_ids[name])
selected = {id(decls[idx]) for idx in needed_decls}
# Re-read in source order, retaining only needed declaration packages. Indexed
# records are subsequently pruned to their reachable DAG.
result = []
for line in source_path.open():
    row = json.loads(line)
    if any(key in row for key in ['meta', 'in', 'il', 'ie']):
        result.append(row)
    else:
        values = [rec for entries in row['inductive'].values() for rec in entries] if 'inductive' in row else list(row.values())
        if any(rec['name'] in needed_decls for rec in values):
            result.append(row)
    if row.get('def', {}).get('name') == name_ids['Nat.xor']:
        break
# trim also handles opaque values, which may occur in a transitive package.
result = trim(result)
out = args.output or (ROOT / ('src/nat_reference.ndjson' if args.corpus == 'init' else 'target/'+args.corpus+'-nat.ndjson'))
out.write_text(''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in result))
print(f'{len(needed_decls)} declarations, {len(result)} records, {out.stat().st_size} bytes')
print('axioms:', [names[row['axiom']['name']] for row in result if 'axiom' in row])
