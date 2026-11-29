"""Check every eligible isomorphism class by direct recomputation of the edge labels."""
from collections import Counter
import argparse, random, json
from tree_census import tree_orders, edge, verify
from constructions import odd, even

def fallback(graph, odd_order):
    # Every accepted witness is checked independently; this is a search, not an existence argument.
    rng=random.Random(repr(graph))
    n=len(graph)
    edges=[edge(v,w) for v,ns in enumerate(graph) for w in ns if v<w]
    labels=list(range(1,n))
    for _ in range(200000):
        rng.shuffle(labels)
        sums=[0]*n
        for (v,w),x in zip(edges, labels):
            sums[v]+=x
            sums[w]+=x
        if len(set(s%n if odd_order else s for s in sums))==n:
            return dict(zip(edges,labels))
    return None

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=17)
    args=parser.parse_args()
    for n,trees in tree_orders(args.limit):
        methods=Counter()
        first_miss={}
        eligible=0
        for graph in trees:
            d=sum(len(ns)==2 for ns in graph)
            if d>3 or n==2:
                continue
            eligible+=1
            out,mode=(odd if n%2 else even)(graph)
            if out is None:
                first_miss.setdefault(str(d),graph)
                out=fallback(graph,bool(n%2))
                mode='direct search' if out is not None else 'unresolved'
            methods[f'{d}: {mode}']+=1
            if out is not None:
                verify(graph,out,n if n%2 else None)
        print(json.dumps(dict(order=n,all_trees=len(trees),eligible=eligible,
                              methods=dict(sorted(methods.items())),first_construction_miss=first_miss)),
              flush=True)
if __name__=='__main__':
    main()
