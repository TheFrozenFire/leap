import os,re,sys
def header_imports(path):
    out=[];incomment=False
    for line in open(path):
        s=line.split('--')[0].strip() if not line.strip().startswith('/-') else line.strip()
        if incomment:
            if '-/' in s: incomment=False
            continue
        if s.startswith('/-'):
            if '-/' not in s[2:]: incomment=True
            continue
        if not s or s.startswith('--') or s=='module' or s.startswith('prelude'): continue
        m=re.match(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',s)
        if m: out.append(m.group(1)); continue
        break
    return out
def graph(root,prefix):
    g={}
    for r,_,fs in os.walk(os.path.join(root,prefix)):
        for f in fs:
            if f.endswith('.lean'):
                p=os.path.join(r,f); m=os.path.relpath(p,root)[:-5].replace('/','.')
                g[m]=[x for x in header_imports(p) if x.startswith(prefix)]
    return g
def closure(g,ts):
    s=set();st=list(ts)
    while st:
        x=st.pop()
        if x in s or x not in g: continue
        s.add(x); st+=g[x]
    return s
def depths(g):
    d={};
    for m in g:
        st=[(m,0)]
        while st:
            x,i=st.pop()
            if x in d: continue
            deps=[y for y in g[x] if y in g]
            if i==0:
                st.append((x,1)); st+=[(y,0) for y in deps if y not in d]
            else:
                d[x]=1+max([d[y] for y in deps],default=0)
    return d
