"""Rooted block constructions, with exact cached search for small symmetric packings."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'ref/anc/scripts'))
import two_deg2_catalog as meng
from tree_census import orient, edge, verify

@lru_cache(None)
def packing(n, indices, need):
    if need == 0:
        return ()
    if len(indices) < 3 * need:
        return None
    a, *rest = indices
    for b, c in combinations(rest, 2):
        if a+b != c and a+b+c != n:
            continue
        later = packing(n, tuple(x for x in rest if x not in (b,c)), need-1)
        if later is not None:
            return ((a,b,c),) + later
    return packing(n, tuple(rest), need)

# Preserve the paper's assembler but replace its bounded randomized packing oracle.
meng.pack = lambda J, n, m_idx, **kwargs: packing(n, tuple(sorted(J)), m_idx)

def assemble(graph, r, q, singles, forced, cores, host, extra=None):
    parent, ch = orient(graph, r)
    owners = [v for v, cs in enumerate(ch) if cs and v not in singles]
    blocks = {v:list(core) for v, core in cores.items()}
    if host:
        w = next((v for v in owners if v not in cores and len(ch[v]) % 2 == 1
                  and len(ch[v]) >= 3), None)
        if w is None:
            return None
        blocks[w] = list(host)
    used = [x % q for core in blocks.values() for x in core]
    used += [forced[ch[v][0]] % q for v in singles if forced[ch[v][0]] != q]
    if 0 in used or len(set(used)) != len(used) or set(used) != {-x % q for x in used}:
        return None
    indices = tuple(i for i in range(1, (q+1)//2) if i not in used)
    slots = {v:len(ch[v])-len(blocks.get(v, [])) for v in owners}
    if any(s < 0 or s == 1 for s in slots.values()):
        return None
    odd = [w for w in owners if slots[w] % 2]
    if len(odd) % 2:
        return None
    triples = packing(q, indices, len(odd)//2)
    if triples is None:
        return None
    pairs = iter(i for i in indices if all(i not in t for t in triples))
    twin = iter(group for t in triples for group in meng.dual_triples(t,q))
    labels = {}
    for v in owners:
        vals = [x % q for x in blocks.get(v, [])]
        s = slots[v]
        if s % 2:
            vals.extend(next(twin))
            s -= 3
        for _ in range(s//2):
            i = next(pairs)
            vals.extend([i,q-i])
        assert sum(vals) % q == (extra or {}).get(v, 0) % q
        for w in ch[v]:
            if w in forced:
                x = forced[w] % q
                if x not in vals:
                    return None
                vals.remove(x)
                labels[edge(v,w)] = x
        for w in ch[v]:
            if w not in forced:
                labels[edge(v,w)] = vals.pop()
        assert not vals
    for v in singles:
        w, = ch[v]
        labels[edge(v,w)] = forced[w] if forced[w] == q else forced[w] % q
    return labels

def root_zero(graph, r):
    """Edge-graceful with prescribed zero vertex r, for zero or two nonadjacent unary vertices."""
    q = len(graph)
    p,ch = orient(graph,r)
    unary = [v for v, cs in enumerate(ch) if len(cs)==1]
    if not unary:
        return assemble(graph,r,q,[],{}, {},[])
    if len(unary) != 2:
        return None
    a,b = unary
    if p[a] == b or p[b] == a:
        return None
    pa,pb = p[a],p[b]
    if pa == pb:
        if len(ch[pa]) % 2 == 0:
            params = [(1,-1,-2,[1,-1],None,[])]
            params.extend(meng.gadget_na_same(q,0,len(ch[pa])))
        else:
            params = meng.gadget_na_same(q,1,len(ch[pa]))
    else:
        params = meng.gadget_na_distinct(q,len(ch[pa])%2,len(ch[pb])%2)
    for alpha,beta,delta,cp,cq,host in params:
        forced = {a:alpha,b:beta,ch[a][0]:delta%q,ch[b][0]:(-delta)%q}
        cores = {pa:cp} if pa==pb else {pa:cp,pb:cq}
        labels=assemble(graph,r,q,unary,forced,cores,host)
        if labels is not None:
            assert verify(graph,labels,q)[r] % q == 0
            return labels
    return None

def odd(graph):
    n=len(graph)
    if n==1:
        return {},'singleton'
    d2=[i for i,ns in enumerate(graph) if len(ns)==2]
    if len(d2)==2:
        # The generator numbers each added leaf after its parent.
        par=[0]+[min(ns)+1 for ns in graph[1:]]
        assert all(par[v]<=v for v in range(1,n))
        res=meng.build(par,n)
        if res:
            g,p=res
            return {edge(v-1,p[v]-1):g[v] for v in g if p[v]},'Meng'
    roots=d2 if d2 else [i for i,ns in enumerate(graph) if len(ns)>=2]
    for r in roots:
        out=root_zero(graph,r)
        if out is not None:
            return out,'rooted blocks'
    return None,'miss'

def delete_leaf(graph, leaf):
    verts=[v for v in range(len(graph)) if v!=leaf]
    index={v:i for i,v in enumerate(verts)}
    return tuple(tuple(index[w] for w in graph[v] if w!=leaf) for v in verts), verts

def even(graph):
    n=len(graph)
    q=n-1
    d2=[i for i,ns in enumerate(graph) if len(ns)==2]
    if len(d2)==2:
        # The largest label occupies the other degree-two vertex's sole child edge.
        for r,b in (d2,d2[::-1]):
            _,ch=orient(graph,r)
            z,=ch[b]
            if ch[z]:
                out=assemble(graph,r,q,[b],{z:q},{},[])
                if out is not None:
                    return out,'unary zero'
    for leaf,ns in enumerate(graph):
        if len(ns)!=1:
            continue
        w,=ns
        small,verts=delete_leaf(graph,leaf)
        support=verts.index(w)
        for r in [support]+[i for i,vs in enumerate(small) if i!=support and len(vs)>=3]:
            out=root_zero(small,r)
            if out is None:
                continue
            sums=verify(small,out,q)
            if r!=support and sums[r]==q:
                out={e:q-x for e,x in out.items()}
                assert verify(small,out,q)[r]>q
            enlarged={edge(verts[a],verts[b]):x for (a,b),x in out.items()}
            enlarged[edge(leaf,w)]=q
            return enlarged,'leaf extension'
    return None,'miss'
