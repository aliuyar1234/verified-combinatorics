"""Retain the two order-eleven witnesses outside the tested swap construction."""
import json
from tree_census import tree_orders,verify
from constructions import odd
from run_census import fallback

for n,trees in tree_orders(11):
    if n!=11: continue
    for g in trees:
        if sum(len(ns)==2 for ns in g)!=3: continue
        candidate,_=odd(g)
        if candidate is not None: continue
        labels=fallback(g,True)
        sums=verify(g,labels,n)
        print(json.dumps(dict(n=n,labels=[[a,b,x] for (a,b),x in sorted(labels.items())],
                              sums=sums,residues=[s%n for s in sums])))
