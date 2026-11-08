# Generates Proof/Nbe/SizedInversion.lean from Proof/Nbe/Sized.lean:
#   python3 gen-inversion.py lean/Proof/Nbe/Sized.lean > lean/Proof/Nbe/SizedInversion.lean
import re, sys
src = open(sys.argv[1]).read()
start = src.index('inductive DerivesS (W : World) : Ctx → Form → Nat → Prop')
end = src.index('/-- A sized derivation is a derivation. -/')
body = src[start:end].split('\n')[1:]
ctors = []; cur = None
for line in body:
    if line.startswith('  | '):
        if cur: ctors.append(cur)
        cur = line[4:].strip()
    elif cur is not None and line.strip():
        cur += ' ' + line.strip()
if cur: ctors.append(cur)

def split_top(s, sep):
    parts=[]; depth=0; i=0; last=0
    while i < len(s):
        c=s[i]
        if c in '([{⟨': depth+=1
        elif c in ')]}⟩': depth-=1
        if depth==0 and s.startswith(sep, i):
            parts.append(s[last:i]); i+=len(sep); last=i; continue
        i+=1
    parts.append(s[last:]); return parts

def split_args(s):
    # split a space-separated application at top level
    parts=[]; depth=0; cur=''
    for ch in s:
        if ch in '([{⟨': depth+=1
        if ch in ')]}⟩': depth-=1
        if ch==' ' and depth==0:
            if cur: parts.append(cur); cur=''
        else: cur+=ch
    if cur: parts.append(cur)
    return parts

forms = {'whnf':2, 'step':2, 'apply':3, 'applyElims':3, 'project':4, 'eval':3}
byform = {f: [] for f in forms}
for c in ctors:
    m = re.match(r'(\w+)\s*\{([^}]*)\}\s*:\s*(.*)$', c)
    name, binders, ty = m.group(1), m.group(2).split(), m.group(3)
    ps = [p.strip() for p in split_top(ty, ' →')]
    concl = ps[-1]; prem = ps[:-1]
    cm = re.match(r'DerivesS W Δ \(\.(\w+) (.*)\) (.*)$', concl)
    if not cm: continue
    form, args, cost = cm.group(1), cm.group(2), cm.group(3)
    if form not in forms: continue
    args = split_args(args)
    assert len(args) == forms[form], (name, args)
    byform[form].append((name, [b for b in binders if b != 'Δ'], args, cost, prem))

out = ['''import Proof.Nbe.Sized

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Inversion of sized derivations

For each of the forms `whnf`, `step`, `apply`, `applyElims`, `project` and
`eval`: a sized derivation is one of the rules concluding that form, with the
rule's premises and the size the rule assigns. Every premise derivation's size
is strictly smaller than the conclusion's. The file is generated from
`Sized.lean` by `gen-inversion.py`. -/
''']
for form, rules in byform.items():
    k = forms[form]
    xs = ['q%d' % i for i in range(k)]
    disj = []; cases = []
    for j, (name, bs, args, cost, prem) in enumerate(rules):
        eqs = ['%s = %s' % (x, a) for x, a in zip(xs, args)] + ['qsz = %s' % cost]
        conj = ' ∧ '.join(eqs + ['(%s)' % p if '→' in p or '∨' in p else p for p in prem])
        disj.append(('∃ %s, %s' % (' '.join(bs), conj)) if bs else conj)
        hs = ['h%d' % i for i in range(len(prem))]
        path = 'Or.inr (' * j
        last = (j == len(rules) - 1)
        inner = '⟨%s⟩' % ', '.join(['_'] * len(bs) + ['rfl'] * (k + 1) + hs)
        if len(bs) + k + 1 + len(hs) == 1:
            inner = 'rfl'
        expr = (path + (inner if last else 'Or.inl ' + inner) + ')' * j) if len(rules) > 1 else inner
        cases.append('  | %s %s => exact %s' % (name, ' '.join(hs), expr))
    out.append('''/-- Inversion of a sized `%s` derivation. -/
theorem DerivesS.%s_inv {W : World} {Δ %s qsz} (hd : DerivesS W Δ (.%s %s) qsz) :
    %s := by
  cases hd with
%s
''' % (form, form, ' '.join(xs), form, ' '.join(xs), ' ∨\n    '.join('(' + d + ')' for d in disj), '\n'.join(cases)))
out.append('end Kernel.Proof.Nbe')
print('\n'.join(out))
