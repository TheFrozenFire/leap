"""Itemise owner fields and payloads independently in the complete six-root export."""
import csv, gzip, hashlib, json, subprocess, sys
from pathlib import Path
out=Path(sys.argv[1]); old,new=sys.argv[2:]
def load(pin):
    with gzip.open(out/(pin+'.jsonl.gz'),'rt') as f:
        header=json.loads(next(f)); records={}; image=None
        for line in f:
            owner,record=json.loads(line); name=record[0]
            assert name not in records
            records[name]=(owner,hashlib.sha256(json.dumps(record,separators=(',',':'),ensure_ascii=False).encode()).hexdigest())
            if name=='Leap.EndStatement.extractedImage':
                nodes=record[1][1][1][1]; image=[json.loads(val.removeprefix('Lean.Literal.strVal ')) for tag,val in nodes if tag=='literal']
                assert ['const',['Bool.false',[]]] in nodes
        return header,records,image
h,a,ai=load(old);k,b,bi=load(new)
assert h==k
with (out/'owner-and-payload.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(['declaration','change','owner_before','owner_after','payload_before','payload_after'])
    for n in sorted(a.keys()|b.keys()):
        x=a.get(n,('','')); y=b.get(n,('',''))
        if x!=y:
            change=('added' if n not in a else 'removed' if n not in b else 'owner only' if x[1]==y[1] else 'payload' if x[0]==y[0] else 'owner and payload')
            w.writerow([n,change,x[0],y[0],x[1],y[1]])
def identity(revision, values):
    path = revision + ':kernel/verification/refinement/generated/Kernel/Generated.stamp'
    lines = subprocess.check_output(['git', 'show', path], text=True).splitlines()
    stamp = dict(line.split(' ', 1) for line in lines)
    keys = ['sources', 'generated', 'charon', 'aeneas', 'lean']
    if 'commit' in stamp:
        keys.insert(0, 'commit')
    compiled = dict(zip(keys, values, strict=True))
    for key, value in compiled.items():
        assert value == stamp[key], (revision, key, value, stamp[key])
    return compiled, stamp


before, _ = identity(old, ai)
after, stamp = identity(new, bi)
with (out/'elaborated-identity.tsv').open('w') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n')
    w.writerow(['field', 'compiled_before', 'compiled_after', 'stamp_after'])
    for key in before | after:
        w.writerow([key, before.get(key, '<added>'), after.get(key, '<removed>'), stamp.get(key, '')])
print(len(a),'→',len(b),'records; checked compiled image fields against the stamp')
