"""Find one signed gadget and a simultaneous maximum packing for each small catalog row."""
from itertools import product
from constructions import packing

def search(q, row, t):
    k=(q-1)//2
    if row=='common2':
        choices=( ([a,-a],[2*a,-2*a]) for a in range(1,k+1) )
    elif row=='even':
        choices=( ([a,-a,b,-b],[b-a,a-b]) for a,b in product(range(1,k+1),repeat=2) )
    elif row=='odd':
        choices=( ([a,w,-a-w,-a,-w,a+w],[2*a,-2*a]) for a,w in product(range(1,k+1),repeat=2) )
    elif row=='commonOdd':
        choices=( ([a,b,-a-b,-a,-b,a+b],[b-a,a-b]) for a,b in product(range(1,k+1),repeat=2) )
    elif row=='mixed':
        choices=( ([a,-a,b,w,-b-w,-b,-w,b+w],[b-a,a-b])
                 for a,b,w in product(range(1,q),repeat=3) )
    else:
        raise ValueError(row)
    for core,singles in choices:
        used={x%q for x in core+singles}
        if 0 in used or len(used)!=len(core)+len(singles):
            continue
        indices=tuple(i for i in range(1,k+1) if i not in used)
        triples=packing(q,indices,t)
        if triples is not None:
            return core,singles,triples
    return None

if __name__=='__main__':
    import json
    for q in range(5,28,2):
        for row,pairs in [('common2',2),('even',3),('odd',4),('commonOdd',4),('mixed',5)]:
            t=((q-1)//2-pairs)//3
            if t>=0:
                print(json.dumps(dict(q=q,row=row,need=t,witness=search(q,row,t))))
