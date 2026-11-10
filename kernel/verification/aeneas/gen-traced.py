# Generates Proof/Nbe/Traced.lean from Proof/Nbe/Judgments.lean:
#   python3 gen-traced.py lean/Proof/Nbe/Judgments.lean > lean/Proof/Nbe/Traced.lean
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

def traced(d, node):
    assert d.startswith('Derives W '), d
    return 'DerivesT W tr ' + d[len('Derives W '):] + ' ' + node

out=[]; erase=[]; record=[]
for idx, c in enumerate(ctors):
    m = re.match(r'(\w+)\s*(\{[^}]*\})?\s*:\s*(.*)$', c)
    name, binders, ty = m.group(1), m.group(2) or '{}', m.group(3)
    ps = split_top(ty)
    concl = ps[-1]; prem = ps[:-1]
    b = binders[1:-1].split()
    assert not any(x.startswith('nd') or x == 'tr' for x in b), (name, b)
    newp=[]; nodes=[]; kinds=[]; conds=[]
    S = '∅'
    for p in prem:
        p=p.strip()
        if p.startswith('Derives '):
            nd='nd%d'%(len(nodes)+1); nodes.append(nd)
            newp.append(traced(p, nd)); kinds.append('d'); conds.append(None)
            S = 'insert %s (%s)' % (nd, S) if S != '∅' else 'insert %s ∅' % nd
        elif p.startswith('(') and '→ Derives ' in p:
            inner = split_top(p[1:-1])
            assert len(inner) == 2, (name, p)
            nd='nd%d'%(len(nodes)+1); nodes.append(nd)
            newp.append('(%s → %s)' % (inner[0], traced(inner[1], nd))); kinds.append('c'); conds.append(inner[0])
            S = '(%s) ∪ Trace.opt (%s) %s' % (S, inner[0], nd)
        else:
            assert 'Derives' not in p, (name,p)
            newp.append(p); kinds.append('o'); conds.append(None)
    out.append('  | %s {%s} :\n      %s' % (name, ' '.join(b + nodes + ['nd']),
        ' →\n      '.join(newp + ['tr.deps nd = %s' % S, 'tr.rule nd = %d' % idx, traced(concl, 'nd')])))
    hs=['h%d'%i for i in range(len(prem))]
    ihs=['ih%d'%i for i,k in enumerate(kinds) if k!='o']
    # erase case
    args=[('ih%d'%i if k!='o' else 'h%d'%i) for i,k in enumerate(kinds)]
    erase.append('  | %s %s => exact .%s %s' % (name, ' '.join(hs+['_', '_']+ihs), name, ' '.join(args)))
    # record case
    lines=['  | %s %s =>' % (name, ' '.join(hs+ihs)), '    intro B0']
    K = len(nodes); acc = '(Build.Acc.start B0)'; j = 0
    for i,k in enumerate(kinds):
        if k == 'o': continue
        j += 1
        step = 'step' if k == 'd' else 'stepOpt'
        lines.append('    obtain ⟨B%d, nd%d, k%d, a%d, t%d⟩ := %s.%s ih%d' % (j, j, j, j, j, acc, step, i))
        acc = 'a%d' % j
    # the keeps chain from B_j to the final trace
    chain = {K: 'k'}
    for jj in range(K-1, 0, -1):
        chain[jj] = '(k%d.trans %s)' % (jj+1, chain[jj+1])
    args=[]; j = 0
    for i,k in enumerate(kinds):
        if k == 'o': args.append('h%d'%i); continue
        j += 1
        if k == 'd': args.append('(t%d Bf %s)' % (j, chain[j]))
        else: args.append('(fun hc => t%d hc Bf %s)' % (j, chain[j]))
    lines.append('    exact %s.close (l := %d) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .%s %s hd hr' % (acc, idx, name, ' '.join(args)))
    record.append('\n'.join(lines))

print('''import Proof.Nbe.Judgments
import Proof.Nbe.ProvenanceSupport

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Executions recorded in a ghost trace

`DerivesT W T Δ f n` is `Derives W Δ f` recorded at node `n` of the ghost
trace `T`: rule by rule the same branches and checks, each premise
derivation recorded at its own node, and the conclusion's node depending
exactly on its premises' nodes (a premise required only under a condition,
only when it holds: `Trace.opt`), and the node recording the rule, so a node
determines the rule deriving it. `DerivesT.derives` forgets the nodes, and
every derivation is recordable into every trace under construction with
fresh nodes (`Derives.traced`, `Build.Records`): one node per derivation, none
shared. The file is generated from `Judgments.lean` by `gen-traced.py`. -/

/-- Successful computations of the evaluator recorded in a ghost trace. -/
inductive DerivesT (W : World) (tr : Trace) : Ctx → Form → Nat → Prop''')
print('\n'.join(out))
print('''
/-- A recorded derivation is a derivation. -/
theorem DerivesT.derives {W : World} {T : Trace} {Δ f n} (h : DerivesT W T Δ f n) : Derives W Δ f := by
  induction h with''')
print('\n'.join(erase))
print('''
/-- **Every derivation is recordable** with fresh nodes, into every trace under
construction. -/
theorem Derives.traced {W : World} {Δ f} (h : Derives W Δ f) :
    Build.Records (fun T n => DerivesT W T Δ f n) := by
  induction h with''')
print('\n'.join(record))
print('''
end Kernel.Proof.Nbe''')
