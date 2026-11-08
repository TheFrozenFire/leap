# Generates Proof/Nbe/DerivesCases.lean from Proof/Nbe/Judgments.lean:
#   python3 gen-cases.py lean/Proof/Nbe/Judgments.lean > lean/Proof/Nbe/DerivesCases.lean
import re, sys
src = open(sys.argv[1]).read()
start = src.index('inductive Derives (W : World) : Ctx → Form → Prop')
end = src.index('abbrev EvalD')
body = src[start:end].split('\n')[1:]
ctors = []; cur = None
for line in body:
    s = line.strip()
    if s.startswith('/-') or s.startswith('--') or s == '':
        continue
    if line.startswith('  | '):
        if cur: ctors.append(cur)
        cur = line[4:].strip()
    else:
        cur += ' ' + s
if cur: ctors.append(cur)

def split_top(s, sep=' → '):
    parts=[]; depth=0; i=0; last=0
    while i < len(s):
        c=s[i]
        if c in '([{⟨': depth+=1
        elif c in ')]}⟩': depth-=1
        if depth==0 and s.startswith(sep, i):
            parts.append(s[last:i]); i+=len(sep); last=i; continue
        i+=1
    parts.append(s[last:]); return parts

def motive(p):
    # 'Derives W X (form)' -> 'M X (form)'
    assert p.startswith('Derives W ')
    return 'M ' + p[len('Derives W '):]

fields=[]; cases=[]
for c in ctors:
    m = re.match(r'(\w+)\s*(\{[^}]*\})?\s*:\s*(.*)$', c)
    name, binders, ty = m.group(1), m.group(2) or '{}', m.group(3)
    ps = split_top(ty)
    concl = ps[-1]; prem = ps[:-1]
    newp=[]; kinds=[]
    for p in prem:
        p=p.strip()
        if p.startswith('Derives '):
            newp.append(p); newp.append(motive(p)); kinds.append('d')
        elif p.startswith('(') and '→ Derives ' in p:
            inner = split_top(p[1:-1])
            newp.append(p)
            newp.append('(' + ' → '.join(inner[:-1] + [motive(inner[-1])]) + ')')
            kinds.append('c')
        else:
            newp.append(p); kinds.append('o')
    fields.append('  %s : ∀ %s,\n      %s' % (name, binders,
        ' →\n      '.join(newp + [motive(concl)])))
    hs=['h%d'%i for i in range(len(prem))]
    ihs=['ih%d'%i for i,k in enumerate(kinds) if k!='o']
    args=[]
    for i,k in enumerate(kinds):
        args.append('h%d'%i)
        if k!='o': args.append('ih%d'%i)
    cases.append('  | %s %s => exact hc.%s %s' % (name, ' '.join(hs+ihs), name, ' '.join(args)))

print('''import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The induction skeleton over `Derives`

`DerivesCases W M` has one field per rule of `Derives`: from the rule's
premises, each derivation premise together with its motive, the motive holds
at the conclusion. `Derives.induction` is the induction. The skeleton is generic in
the motive, so the joint semantic motive can be refined without touching it.
The file is generated from `Judgments.lean` by `gen-cases.py`. -/

/-- One induction step per rule of `Derives`, for the motive `M`. -/
structure DerivesCases (W : World) (M : Ctx → Form → Prop) : Prop where''')
print('\n'.join(fields))
print('''
/-- **The induction**: a motive with every case holds at every derivation. -/
theorem Derives.induction {W : World} {M : Ctx → Form → Prop} (hc : DerivesCases W M) {Δ f}
    (h : Derives W Δ f) : M Δ f := by
  induction h with''')
print('\n'.join(cases))
print('''
end Kernel.Proof.Nbe''')
