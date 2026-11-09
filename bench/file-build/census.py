#!/usr/bin/env python3
"""census.py OUT: the census board of census.sh's output, one column per project (OUT/P).

Rows: modules and commands, then declarations by kind, the features of declarations, scope commands, syntax
extensions and Lean code a file runs, attributes and #-commands. A module declares its own syntax when it has a
`syntax`, `macro`, `macro_rules`, `notation` (or mixfix), `declare_syntax_cat` or `syntax_abbrev` command; its own
elaborators when it has an `elab`, `elab_rules`, `simproc`, `initialize` command or a declaration with an
elaborator attribute (`tactic`, `term_elab`, `command_elab`, `macro`, `simproc`, ...); and runs Lean code when it
has a #-command that evaluates (`#eval`, `run_cmd`, `run_tac`, ...)."""
import collections, json, os, sys

out = sys.argv[1]
projects = sorted(p for p in os.listdir(out) if os.path.isdir(f'{out}/{p}'))

SYNTAX = {'syntax', 'macro', 'macro_rules', 'notation', 'mixfix', 'declare_syntax_cat', 'syntax_abbrev', 'syntaxCat',
          'syntaxAbbrev', 'macroRules', 'notationItem'}
ELAB = {'elab', 'elab_rules', 'elabRules', 'simprocDecl', 'simprocPatternBuiltin', 'simprocPattern', 'initialize',
        'builtin_initialize', 'dsimproc', 'simproc'}
ELAB_ATTRS = {'tactic', 'term_elab', 'command_elab', 'macro', 'simproc', 'dsimproc', 'builtin_tactic', 'term_parser',
              'command_parser', 'tactic_parser', 'delab', 'app_unexpander', 'norm_num', 'positivity', 'aesop',
              'linter', 'gcongr_forward', 'init', 'builtin_init'}
EVAL_ATOMS = {'#eval', '#eval!', 'run_cmd', 'run_elab', 'run_meta', '#guard', '#guard_msgs', '#print', '#check',
              '#reduce', '#synth', '#exit', '#test'}


def last(n):
    return str(n[-1]) if n else ''


def censused(p):
    for m in open(f'{out}/{p}/modules.txt').read().split():
        path = f'{out}/{p}/{m}.jsonl'
        yield m, ([json.loads(l) for l in open(path)] if os.path.exists(path) else None)


rows = collections.defaultdict(lambda: collections.Counter())
order = []


def count(row, p, k=1):
    if row not in rows:
        order.append(row)
    rows[row][p] += k


for p in projects:
    for m, cmds in censused(p):
        count(('modules', 'all'), p)
        if cmds is None:
            count(('modules', 'census failed'), p)
            continue
        own_syntax = own_elab = runs = False
        for c in cmds:
            count(('commands', 'all'), p)
            if not c['ok']:
                count(('commands', 'with errors in stock'), p)
            kind, inner = last(c['kind']), last(c['inner'])
            if inner in ('declaration', 'mutual', 'lemma'):
                dk = inner if inner != 'declaration' else last(c['declKind'])
                count(('declarations', dk), p)
                for f in c['features']:
                    count(('declaration features', f), p)
                if not c['features']:
                    count(('declaration features', 'none of them'), p)
                for mod in c['modifiers']:
                    count(('declaration modifiers', mod), p)
                if ELAB_ATTRS & set(c['attributes']):
                    own_elab = True
            elif inner in SYNTAX or inner.startswith('mixfix') or (c['firstAtom'] or '') in {'notation', 'infix', 'infixl', 'infixr', 'prefix', 'postfix'}:
                count(('syntax extensions', inner), p)
                own_syntax = True
            elif inner in ELAB:
                count(('elaborators', inner), p)
                own_elab = True
            elif (c['firstAtom'] or '').startswith('#') or (c['firstAtom'] or '') in EVAL_ATOMS:
                count(('#-commands and Lean code', c['firstAtom']), p)
                if c['firstAtom'] in {'#eval', '#eval!', 'run_cmd', 'run_elab', 'run_meta'}:
                    runs = True
            else:
                count(('other commands', inner), p)
            if kind == 'in':
                count(('other commands', '… in'), p)
            for a in c['attributes']:
                count(('attributes', a), p)
        if own_syntax:
            count(('modules', 'declaring syntax or macros'), p)
        if own_elab:
            count(('modules', 'declaring elaborators'), p)
        if runs:
            count(('modules', 'running Lean code (#eval, run_cmd)'), p)

print('| | ' + ' | '.join(projects) + ' | total |')
print('| --- |' + ' ---: |' * (len(projects) + 1))
for section in dict.fromkeys(s for s, _ in order):
    keys = [k for s, k in order if s == section]
    keys.sort(key=lambda k: -sum(rows[(section, k)].values()))
    if section in ('attributes', 'other commands', '#-commands and Lean code'):
        keys = keys[:20]
    print(f'| **{section}** |' + ' |' * (len(projects) + 1))
    for k in keys:
        r = rows[(section, k)]
        print(f'| {k} | ' + ' | '.join(str(r[p]) for p in projects) + f' | {sum(r.values())} |')
