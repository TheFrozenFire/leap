# Generates Proof/Nbe/Sized.lean from Proof/Nbe/Judgments.lean:
#   python3 gen-sized.py lean/Proof/Nbe/Judgments.lean > lean/Proof/Nbe/Sized.lean
import re, sys
src = open(sys.argv[1]).read()
start = src.index('inductive Derives (W : World) : Ctx → Form → Prop')
end = src.index('abbrev EvalD')
body = src[start:end].split('\n')[1:]
# collect constructors
ctors = []; cur = None
for line in body:
    s = line.strip()
    if s.startswith('/-') or s.startswith('--') or s == '':
        if cur is not None and s.startswith('/-'):
            pass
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

out=[]; erase=[]; sized=[]
for c in ctors:
    m = re.match(r'(\w+)\s*(\{[^}]*\})?\s*:\s*(.*)$', c)
    name, binders, ty = m.group(1), m.group(2) or '{}', m.group(3)
    ps = split_top(ty)
    concl = ps[-1]; prem = ps[:-1]
    assert concl.startswith('Derives '), (name, concl)
    newp=[]; svars=[]; kinds=[]
    for p in prem:
        p=p.strip()
        if p.startswith('Derives '):
            sv='s%d'%(len(svars)+1); svars.append(sv)
            newp.append('DerivesS'+p[len('Derives'):]+' '+sv); kinds.append('d')
        elif p.startswith('(') and '→ Derives ' in p:
            inner = split_top(p[1:-1])
            assert inner[-1].startswith('Derives ')
            sv='s%d'%(len(svars)+1); svars.append(sv)
            inner[-1]='DerivesS'+inner[-1][len('Derives'):]+' '+sv
            newp.append('('+' → '.join(inner)+')'); kinds.append('c')
        else:
            assert 'Derives' not in p, (name,p)
            newp.append(p); kinds.append('o')
    b = binders[1:-1].split()
    allb = b + svars
    cost = ' + '.join(svars + ['1']) if svars else '1'
    out.append('  | %s {%s} :\n      %s' % (name, ' '.join(allb),
        ' →\n      '.join(newp + ['DerivesS'+concl[len('Derives'):]+' (%s)' % cost])))
    # erase case
    hs=['h%d'%i for i in range(len(prem))]
    ihs=['ih%d'%i for i,k in enumerate(kinds) if k!='o']
    args=[ ('ih%d'%i if k!='o' else 'h%d'%i) for i,k in enumerate(kinds)]
    erase.append('  | %s %s => exact .%s %s' % (name, ' '.join(hs+ihs), name, ' '.join(args)))
    # sized case
    lines=['  | %s %s =>' % (name, ' '.join(hs+ihs))]
    args=[]
    for i,k in enumerate(kinds):
        if k=='d':
            lines.append('    obtain ⟨_, ih%d⟩ := ih%d' % (i,i)); args.append('ih%d'%i)
        elif k=='c':
            lines.append('    obtain ⟨_, ih%d⟩ := cond_sized ih%d' % (i,i)); args.append('ih%d'%i)
        else: args.append('h%d'%i)
    lines.append('    exact ⟨_, .%s %s⟩' % (name, ' '.join(args)))
    sized.append('\n'.join(lines))

print('''import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Executions with costs

`DerivesS W Δ f s` is `Derives W Δ f` with the size `s` of its derivation: rule
by rule the same branches and checks, the conclusion's size one more than the
sum of its premises' sizes. Sizes are positive. They are the costs the
step-indexed logical relation consumes; `DerivesS.derives` and
`Derives.sized` show the two judgments have the same instances. The file is
generated from `Judgments.lean` by `gen-sized.py`. -/

/-- Successful computations of the evaluator with the sizes of their derivations. -/
inductive DerivesS (W : World) : Ctx → Form → Nat → Prop''')
print('\n'.join(out))
print('''
/-- A sized derivation is a derivation. -/
theorem DerivesS.derives {W : World} {Δ f s} (h : DerivesS W Δ f s) : Derives W Δ f := by
  induction h with''')
print('\n'.join(erase))
print('''
theorem cond_sized {c : Prop} {P : Nat → Prop} (h : c → ∃ s, P s) : ∃ s, c → P s := by
  by_cases hc : c
  · obtain ⟨s, hs⟩ := h hc
    exact ⟨s, fun _ => hs⟩
  · exact ⟨0, fun h' => absurd h' hc⟩

/-- Every derivation has a size. -/
theorem Derives.sized {W : World} {Δ f} (h : Derives W Δ f) : ∃ s, DerivesS W Δ f s := by
  induction h with''')
print('\n'.join(sized))
print('''
/-- Sizes are positive. -/
theorem DerivesS.pos {W : World} {Δ f s} (h : DerivesS W Δ f s) : 0 < s := by
  cases h <;> omega

end Kernel.Proof.Nbe''')
