#!/usr/bin/env python3
"""Generate adversarial exports from permitted corpus data, not checker source."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'verification/counterexamples'


def primitive_prefix(wanted, with_quotients=False):
    rows, names, found = [], {0: ''}, set()
    quotients = set()
    with (ROOT / 'resources/arena/_build/tests/init.ndjson').open() as source:
        for line in source:
            row = json.loads(line)
            if 'in' in row:
                rec = row.get('str', row.get('num'))
                names[row['in']] = names[rec['pre']] + ('.' if rec['pre'] else '') + str(rec.get('str', rec.get('i')))
                rows.append(row)
            elif any(key in row for key in ['meta', 'il', 'ie']):
                rows.append(row)
            elif 'inductive' in row:
                group_names = {names[d['name']] for d in row['inductive']['types']}
                if group_names & wanted:
                    rows.append(row)
                    found |= group_names
            elif 'quot' in row and with_quotients:
                rows.append(row)
                quotients.add(row['quot']['kind'])
            if wanted <= found and (not with_quotients or len(quotients) == 4):
                return rows, names
    raise RuntimeError(f'Missing primitive families: {wanted - found}')


def trim(rows):
    """Retain exactly the indexed DAG reachable from declarations."""
    tables = {key: {r[key]: r for r in rows if key in r} for key in ['in', 'il', 'ie']}
    needed = {key: set() for key in tables}

    def need(key, idx):
        if idx in needed[key] or (idx == 0 and key != 'ie'):
            return
        needed[key].add(idx)
        row = tables[key][idx]
        if key == 'in':
            need('in', row.get('str', row.get('num'))['pre'])
        elif key == 'il':
            if 'param' in row:
                need('in', row['param'])
            elif 'succ' in row:
                need('il', row['succ'])
            else:
                for idx in row.get('max', row.get('imax')):
                    need('il', idx)
        elif 'sort' in row:
            need('il', row['sort'])
        elif 'const' in row:
            need('in', row['const']['name'])
            for idx in row['const']['us']:
                need('il', idx)
        elif 'app' in row:
            for key in ['fn', 'arg']:
                need('ie', row['app'][key])
        elif 'lam' in row or 'forallE' in row:
            rec = row.get('lam', row.get('forallE'))
            need('in', rec['name'])
            need('ie', rec['type'])
            need('ie', rec['body'])
        elif 'letE' in row:
            rec = row['letE']
            need('in', rec['name'])
            for key in ['type', 'value', 'body']:
                need('ie', rec[key])
        elif 'proj' in row:
            rec = row['proj']
            need('in', rec['typeName'])
            need('ie', rec['struct'])
        elif 'mdata' in row:
            need('ie', row['mdata']['expr'])

    def decl(rec):
        need('in', rec['name'])
        need('ie', rec['type'])
        for idx in rec['levelParams']:
            need('in', idx)
        for key in ['ctors', 'all']:
            for idx in rec.get(key, []):
                need('in', idx)
        if 'induct' in rec:
            need('in', rec['induct'])
        for rule in rec.get('rules', []):
            need('in', rule['ctor'])
            need('ie', rule['rhs'])
        if 'value' in rec:
            need('ie', rec['value'])

    for row in rows:
        if 'inductive' in row:
            for decls in row['inductive'].values():
                for rec in decls:
                    decl(rec)
        for key in ['axiom', 'def', 'thm', 'opaque', 'quot']:
            if key in row:
                decl(row[key])
    return [r for r in rows if not any(key in r for key in tables) or
            any(key in r and r[key] in needed[key] for key in tables)]


class Builder:
    def __init__(self, rows, names):
        self.rows = rows
        self.names = {name: idx for idx, name in names.items()}
        self.next = 10**12

    def fresh(self):
        self.next += 1
        return self.next

    def name(self, name):
        if name not in self.names:
            pre, _, suffix = name.rpartition('.')
            pre = self.name(pre)
            idx = self.fresh()
            self.rows.append({'in': idx, 'str': {'pre': pre, 'str': suffix}})
            self.names[name] = idx
        return self.names[name]

    def level(self, key, value):
        idx = self.fresh()
        self.rows.append({'il': idx, key: value})
        return idx

    def expr(self, key, value):
        idx = self.fresh()
        self.rows.append({'ie': idx, key: value})
        return idx

    def c(self, name, *levels):
        return self.expr('const', {'name': self.name(name), 'us': list(levels)})

    def app(self, fn, *args):
        for arg in args:
            fn = self.expr('app', {'fn': fn, 'arg': arg})
        return fn

    def pi(self, dom, body):
        return self.expr('forallE', {'name': 0, 'type': dom, 'body': body, 'binderInfo': 'default'})

    def lam(self, dom, body):
        return self.expr('lam', {'name': 0, 'type': dom, 'body': body, 'binderInfo': 'default'})

    def b(self, idx):
        return self.expr('bvar', idx)

    def declaration(self, name, ty, value=None, params=(), theorem=False):
        idx = self.name(name)
        rec = {'name': idx, 'levelParams': list(params), 'type': ty}
        if value is None:
            rec['isUnsafe'] = False
            key = 'axiom'
        else:
            rec.update(value=value, all=[idx])
            key = 'thm' if theorem else 'def'
            if not theorem:
                rec.update(hints='abbrev', safety='safe')
        self.rows.append({key: rec})

    def write(self, path):
        rows = trim(self.rows)
        path.write_text(''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in rows))
        print(f'{path.relative_to(ROOT)}: {len(rows)} records, {path.stat().st_size} bytes')


def sorry_witness():
    builder = Builder(*primitive_prefix({'Bool'}))
    u = builder.name('soundness_u')
    level = builder.level('param', u)
    sort = builder.expr('sort', level)
    ty = builder.pi(sort, builder.pi(builder.c('Bool'), builder.b(1)))
    builder.declaration('sorryAx', ty, params=[u])
    builder.write(OUT / 'sorry-axiom.ndjson')


def sorry_use_witness():
    b = Builder(*primitive_prefix({'Bool', 'False'}))
    u = b.name('soundness_u')
    level = b.level('param', u)
    sort = b.expr('sort', level)
    ty = b.pi(sort, b.pi(b.c('Bool'), b.b(1)))
    b.declaration('sorryAx', ty, params=[u])
    false = b.c('False')
    value = b.app(b.c('sorryAx', 0), false, b.c('Bool.false'))
    b.declaration('excluded_false', false, value, theorem=True)
    b.write(OUT / 'excluded-axiom-use.ndjson')


def marker_identity_witness():
    b = Builder([{'meta': {'format': {'version': '3.1.0'}}}], {0: ''})
    one = b.level('succ', 0)
    type_ = b.expr('sort', one)
    prop = b.expr('sort', 0)
    identity_type = b.pi(type_, b.pi(b.b(0), b.b(1)))
    identity_value = b.lam(type_, b.lam(b.b(0), b.b(0)))
    b.declaration('modelIdentity', identity_type, identity_value)
    predicate_type = b.pi(b.b(1), prop)
    plain_domain = b.app(b.b(0), b.b(1))
    computed_domain = b.app(b.b(0), b.app(b.c('modelIdentity'), b.b(2), b.b(1)))
    plain_result = b.app(b.b(1), b.b(2))
    computed_result = b.app(b.b(1), b.app(b.c('modelIdentity'), b.b(3), b.b(2)))
    for name, domain, result in [
        ('modelForward', plain_domain, computed_result),
        ('modelBackward', computed_domain, plain_result),
    ]:
        ty = b.pi(type_, b.pi(b.b(0), b.pi(predicate_type, b.pi(domain, result))))
        value = b.lam(type_, b.lam(b.b(0), b.lam(predicate_type, b.lam(domain, b.b(0)))))
        b.declaration(name, ty, value, theorem=True)
    b.write(OUT / 'marker-identity.ndjson')


def quotient_prop_control():
    b = Builder(*primitive_prefix({'Nat', 'Eq', 'True'}, with_quotients=True))
    one = b.level('succ', 0)
    true, nat = b.c('True'), b.c('Nat')
    zero = b.expr('natVal', '0')
    relation = b.lam(true, b.lam(true, true))
    function = b.lam(true, zero)
    refl = b.app(b.c('Eq.refl', one), nat, zero)
    respect = b.lam(true, b.lam(true, b.lam(true, refl)))
    quotient = b.app(b.c('Quot.mk', 0), true, relation, b.c('True.intro'))
    lifted = b.app(b.c('Quot.lift', 0, one), true, relation, nat, function, respect, quotient)
    equation = b.app(b.c('Eq', one), nat, lifted, zero)
    b.declaration('quotient_prop_reduces', equation, refl, theorem=True)
    b.write(OUT / 'quotient-prop.ndjson')


def arithmetic_witness():
    b = Builder(*primitive_prefix({'Nat', 'Eq', 'False', 'True'}))
    one = b.level('succ', 0)
    nat, false, true = b.c('Nat'), b.c('False'), b.c('True')
    zero, litone, two = [b.expr('natVal', str(n)) for n in range(3)]
    prop = b.expr('sort', 0)
    eq = b.c('Eq', one)
    refl = b.c('Eq.refl', one)
    eqrec = b.c('Eq.rec', 0, one)
    add = b.c('Nat.add')
    b.declaration('Nat.add', b.pi(nat, b.pi(nat, nat)), b.lam(nat, b.lam(nat, zero)))
    addxy = b.app(add, b.b(1), b.b(0))
    h0ty = b.pi(nat, b.pi(nat, b.app(eq, nat, addxy, zero)))
    h0val = b.lam(nat, b.lam(nat, b.app(refl, nat, zero)))
    b.declaration('addition_is_zero', h0ty, h0val, theorem=True)
    b.write(OUT / 'arithmetic-ordinary.ndjson')
    add11 = b.app(add, litone, litone)
    b.declaration('addition_is_two', b.app(eq, nat, add11, two), b.app(refl, nat, two), theorem=True)
    # Transport (add 1 1 = 0) along the spurious arithmetic equation.
    motive = b.lam(nat, b.lam(b.app(eq, nat, add11, b.b(0)), b.app(eq, nat, b.b(1), zero)))
    h0 = b.app(b.c('addition_is_zero'), litone, litone)
    h20 = b.app(eqrec, nat, add11, motive, h0, two, b.c('addition_is_two'))
    b.declaration('two_equals_zero', b.app(eq, nat, two, zero), h20, theorem=True)
    # P zero = False, P (succ n) = True, using only the primitive recursor.
    natrec = b.c('Nat.rec', one)
    sort_motive = b.lam(nat, prop)
    step = b.lam(nat, b.lam(prop, true))
    predicate = b.lam(nat, b.app(natrec, sort_motive, false, step, b.b(0)))
    motive = b.lam(nat, b.lam(b.app(eq, nat, two, b.b(0)), b.app(predicate, b.b(1))))
    bad = b.app(eqrec, nat, two, motive, b.c('True.intro'), zero, b.c('two_equals_zero'))
    b.declaration('bad', false, bad, theorem=True)
    b.write(OUT / 'arithmetic-false.ndjson')


def string_witness(with_support=False, primitive='String', axiom_support=False):
    b = Builder(*primitive_prefix({'False', 'Nat', 'List'} if with_support else {'False'}))
    u = b.name('soundness_u')
    level = b.level('param', u)
    one = b.level('succ', 0)
    string = b.c(primitive)
    type_ = b.expr('sort', one)
    sort_u = b.expr('sort', level)
    motive_type = b.pi(string, sort_u)
    result = b.app(b.b(1), b.b(0))
    rec_type = b.pi(motive_type, b.pi(string, result))
    sn, rn = b.name(primitive), b.name(primitive+'.rec')
    b.rows.append({'inductive': {
        'types': [{'name': sn, 'levelParams': [], 'type': type_, 'isUnsafe': False,
                   'numParams': 0, 'numIndices': 0, 'ctors': [], 'all': [sn],
                   'numNested': 0, 'isRec': False, 'isReflexive': False}],
        'ctors': [],
        'recs': [{'name': rn, 'levelParams': [u], 'type': rec_type, 'isUnsafe': False,
                  'numParams': 0, 'numIndices': 0, 'numMotives': 1, 'numMinors': 0,
                  'all': [sn], 'k': False, 'rules': []}]}})
    if with_support:
        nat = b.c('Nat')
        b.declaration('Char', type_, nat)
        char = b.c('Char')
        b.declaration('Char.ofNat', b.pi(nat, char), b.lam(nat, b.b(0)))
        chars = b.app(b.c('List', 0), char)
        if axiom_support:
            b.declaration('String.ofList', b.pi(chars, string))
        else:
            b.declaration('String.ofList', b.pi(chars, nat), b.lam(chars, b.expr('natVal', '0')))
    false = b.c('False')
    motive = b.lam(string, false)
    literal = b.expr('strVal', '') if primitive == 'String' else b.expr('natVal', '0')
    bad = b.app(b.c(primitive+'.rec', 0), motive, literal)
    b.declaration('bad', false, bad, theorem=True)
    filename = 'literal-excluded-axiom.ndjson' if axiom_support else (
        'string-wrong-constructor.ndjson' if with_support else primitive.lower()+'-false.ndjson')
    b.write(OUT / filename)


def false_constructor_witness():
    rows, names = primitive_prefix({'True'})
    for row in rows:
        if row.get('str', {}).get('pre') == 0 and row['str']['str'] == 'True':
            row['str']['str'] = 'False'
    names = {idx: ('False'+name[4:] if name == 'True' or name.startswith('True.') else name)
             for idx, name in names.items()}
    b = Builder(rows, names)
    b.declaration('bad', b.c('False'), b.c('False.intro'), theorem=True)
    b.write(OUT / 'false-constructor.ndjson')


def string_control():
    b = Builder(*primitive_prefix({'Nat', 'List'}))
    one = b.level('succ', 0)
    type_ = b.expr('sort', one)
    nat = b.c('Nat')
    b.declaration('String', type_, nat)
    b.declaration('Char', type_, nat)
    char, string = b.c('Char'), b.c('String')
    b.declaration('Char.ofNat', b.pi(nat, char), b.lam(nat, b.b(0)))
    chars = b.app(b.c('List', 0), char)
    b.declaration('String.ofList', b.pi(chars, string), b.lam(chars, b.expr('natVal', '0')))
    for i, text in enumerate(['', 'abc', 'λ🦀']):
        b.declaration(f'literal{i}', string, b.expr('strVal', text))
    b.write(OUT / 'string-ordinary.ndjson')


def universe_membership_witness():
    b = Builder(*primitive_prefix({'Eq'}))
    one = b.level('succ', 0)
    two = b.level('succ', one)
    prop = b.expr('sort', 0)
    type_ = b.expr('sort', one)
    b.declaration('misclassifiedProp', prop, prop)
    p = b.c('misclassifiedProp')
    ty = b.app(b.c('Eq', two), type_, p, prop)
    value = b.app(b.c('Eq.refl', two), type_, prop)
    b.declaration('badMembership', ty, value, theorem=True)
    b.write(OUT / 'universe-membership.ndjson')


def let_annotation_cases():
    destination = ROOT / 'verification/typing-cases'
    destination.mkdir(exist_ok=True)
    for valid in [False, True]:
        b = Builder(*primitive_prefix({'True', 'Nat'}))
        nat, true = b.c('Nat'), b.c('True')
        intro = b.c('True.intro')
        value = b.expr('natVal', '0') if valid else intro
        term = b.expr('letE', {'name': 0, 'type': nat, 'value': value,
                              'body': intro, 'nondep': True})
        b.declaration('letAnnotation', true, term)
        b.write(destination / ('good-let-annotation.ndjson' if valid else 'bad-let-annotation.ndjson'))


def duplicate_driver_cases():
    b = Builder(*primitive_prefix({'False', 'True'}))
    false, true, intro = b.c('False'), b.c('True'), b.c('True.intro')
    ignored, kept = b.name('ignoredBad'), b.name('keptGood')
    bad = dict(name=ignored, levelParams=[], type=false, value=intro, all=[ignored])
    good = dict(name=kept, levelParams=[], type=true, value=intro, all=[kept])
    b.rows += [{'thm': bad}, {'thm': good}]
    rows = trim(b.rows)
    prefix = ''.join(json.dumps(r, separators=(',', ':')) + '\n' for r in rows[:-2])
    folder = ROOT / 'verification/driver-cases'
    folder.mkdir(exist_ok=True)
    for escaped in [False, True]:
        key = '"\\u0074hm"' if escaped else '"thm"'
        text = prefix + '{"thm":' + json.dumps(bad, separators=(',', ':')) + ',' + key + ':' + json.dumps(good, separators=(',', ':')) + '}\n'
        filename = 'duplicate-escaped-record.ndjson' if escaped else 'duplicate-record.ndjson'
        (folder / filename).write_text(text)


if __name__ == '__main__':
    OUT.mkdir(exist_ok=True)
    sorry_witness()
    sorry_use_witness()
    marker_identity_witness()
    quotient_prop_control()
    arithmetic_witness()
    string_witness()
    string_witness(True)
    string_witness(True, axiom_support=True)
    string_witness(primitive='Nat')
    string_control()
    false_constructor_witness()
    universe_membership_witness()
    let_annotation_cases()
    duplicate_driver_cases()
