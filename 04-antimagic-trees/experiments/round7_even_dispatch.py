"""Replay the branch-leaf reduction and the remaining chain and order-ten cases."""
from collections import Counter
from tree_census import orient, tree_orders
from round6_even_structural import cubic_with_four_pendant_sites


def classify(g):
    n=len(g)
    sites={v for v,ns in enumerate(g) if len(ns)==2}
    assert len(sites)==4
    branches=[v for v,ns in enumerate(g) if len(ns)>=3]
    if len(branches)<=1:return 'one branch'
    leaves=[v for v,ns in enumerate(g) if len(ns)==1]
    choices=[(l,g[l][0]) for l in leaves if len(g[g[l][0]])>=3]
    if not choices:
        parents=[g[l][0] for l in leaves]
        assert len(parents)==len(set(parents)) and set(parents)<=sites
        assert n<=2*len(leaves)+2<=10
        assert n==10 and len(branches)==2 and len(leaves)==4
        assert all(len(g[b])==3 for b in branches)
        return 'order ten double star'
    for l,r in choices:
        _,kids=orient(g,r)
        kids[r].remove(l)
        grouped=[]
        residual=list(map(len,kids))
        for v,ch in enumerate(kids):
            if v in sites:continue
            paths=[]
            for u in ch:
                path=[]
                while u in sites:
                    path.append(u)
                    u,=kids[u]
                if path:paths.append(tuple(path))
            if paths:
                paths.sort(key=lambda path:(len(path),path))
                k=len(paths)
                w=min(len(ch),k+2+(len(ch)-k-2)%2) if len(ch)>=k+2 else len(ch)
                residual[v]-=w
                for path in paths:
                    for u in path:residual[u]-=1
                grouped.append(((tuple(map(len,paths)),w),v,paths))
        grouped.sort()
        key=tuple(x for x,_,_ in grouped)
        assert all(w>=0 and w!=1 for w in residual)
        p=sum((w-3*(w%2))//2 for w in residual)
        t=sum(w%2 for w in residual)-sum(w for _,w in key)%2
        chain = key==(((1,3),2),) or (key==(((4,),2),) and (n-1,p,t) in [(13,0,2),(19,0,4)])
        if chain:
            _,z,paths=grouped[0]
            if len(paths)==2:
                (b,), (c,root,a)=paths
            else:
                (c,a,root,b),=paths
            _,other=orient(g,root)
            assert other[c]==[z] and z not in (a,b) and b not in g[a]
            assert len(g[z])>=3 and (n!=12 or c in other[root])
        if l==choices[0][0]:method='chain cut' if chain else 'root at support'
    return method


if __name__=='__main__':
    for n,trees in tree_orders(16):
        if n<10 or n%2:continue
        counts=Counter(classify(g) for g in trees if sum(len(ns)==2 for ns in g)==4)
        print(n,dict(counts),flush=True)
    for b in range(4,129):assert classify(cubic_with_four_pendant_sites(b))=='root at support'
    print('Cubic degree-three support family checked through order 262.')
