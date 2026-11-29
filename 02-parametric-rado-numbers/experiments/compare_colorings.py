"""Compare SAT models with the proved lower coloring, up to color permutation."""
from itertools import permutations
from pathlib import Path
import json

def color(a,b,v):
    if v%(a*a)==0:
        x=v//(a*a)
        r=x*pow(a,-1,b)%b
        red=2*x<a*b if r==0 else x<a*r or (x==a*r and a<=r)
        return 1 if red else 2
    if v%a==0:
        return 0
    return 1 if 2*(v%a)<a else 2

for line in Path(__file__).with_name('aab_colorings.jsonl').read_text().splitlines():
    obj=json.loads(line)
    a,b=obj['a'],obj['b']
    model=list(map(int,obj['coloring']))
    n=len(model)
    reference=[color(a,b,v) for v in range(1,n+1)]
    table=[[0]*3 for _ in range(3)]
    layer=[0]*3
    for v,(c,d) in enumerate(zip(model,reference),1):
        table[c][d]+=1
        if v%a==0 and v%(a*a): layer[c]+=1
    agreement=max(sum(table[i][pi[i]] for i in range(3)) for pi in permutations(range(3)))
    # Check both assignments with an independent reflection test.
    for colors in (model,reference):
        f=[0]*3
        r=[0]*3
        for v,c in enumerate(colors,1):
            f[c]|=1<<v
            r[c]|=1<<(n-v)
        for z in range(a,n+1,a):
            c=colors[z-1]
            shift=(z//a)*b-n
            assert not f[c] & (r[c]<<shift if shift>=0 else r[c]>>-shift)
    print(json.dumps(dict(a=a,b=b,n=n,matched=agreement,middle_layer=layer,contingency=table)))
