"""Test the largest-label constructions for exactly three degree-two vertices."""
import json
from collections import Counter
from constructions import assemble, meng
from tree_census import orient,edge,tree_orders,verify

def reflection(q,labels):
    return {e:(q if x==q else q-x) for e,x in labels.items()}

def finish(g,out):
    if out is None: return None
    q=len(g)-1
    for lab in (out,reflection(q,out)):
        sums=[sum(lab[edge(v,w)] for w in ns) for v,ns in enumerate(g)]
        if len(set(sums))==len(g):
            verify(g,lab)
            return lab

def build(g):
    q=len(g)-1
    d=[v for v,ns in enumerate(g) if len(ns)==2]
    branches=[r for r,ns in enumerate(g) if len(ns)>=3]
    for r in branches:
        p,ch=orient(g,r)
        for mid in d:
            a=p[mid]
            c=ch[mid][0]
            if a in d and c in d and p[a]==r:
                z=ch[c][0]
                # Pool one symmetric pair for the bottom two singleton blocks.
                for x in range(1,q):
                    out=assemble(g,r,q,d,{mid:q,c:x,z:q-x},{},[])
                    lab=finish(g,out)
                    if lab: return 'consecutive',lab
    for r in branches:
        p,ch=orient(g,r)
        for cut in d:
            z=ch[cut][0]
            a,b=(v for v in d if v!=cut)
            if b in g[a] or z in (a,b): continue
            pa,pb=p[a],p[b]
            if pa==pb and len(ch[pa])%2==0:
                params=[(x,-x,(-2*x)%q,[x,-x],None,[]) for x in range(1,(q+1)//2)]
                params.extend(meng.gadget_na_same(q,0,len(ch[pa])))
            elif pa==pb:
                params=meng.gadget_na_same(q,1,len(ch[pa]))
            else:
                params=meng.gadget_na_distinct(q,len(ch[pa])%2,len(ch[pb])%2)
            for alpha,beta,delta,cp,cq,host in params:
                forced={a:alpha,b:beta,ch[a][0]:delta%q,ch[b][0]:(-delta)%q,z:q}
                cores={pa:cp} if pa==pb else {pa:cp,pb:cq}
                out=assemble(g,r,q,d,forced,cores,host)
                lab=finish(g,out)
                if lab: return 'nonadjacent remainder',lab
    return 'miss',None

if __name__=='__main__':
    for n,trees in tree_orders(16):
        if n%2 or n<4: continue
        methods=Counter();misses=[]
        for g in trees:
            if sum(len(ns)==2 for ns in g)!=3: continue
            method,lab=build(g);methods[method]+=1
            if lab is None: misses.append(g)
        print(json.dumps(dict(order=n,methods=methods,misses=misses)),flush=True)
