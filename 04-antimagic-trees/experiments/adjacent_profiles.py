"""Check both adjacent-chain cores, allowing their declared parameters to vary."""
import json
from constructions import packing,meng
for q in range(5,26,2):
    for odd in (0,1):
        budget=2+2*odd
        if q<2*budget+1: continue
        m=((q-1)//2-budget)//3
        found=None
        for need in range(m,-1,-1):
            for a,core,_,host in meng.gadget_adj(q,True,odd,odd):
                used={x%q for x in [-a,2*a]+core+host}
                ts=packing(q,tuple(i for i in range(1,(q+1)//2) if i not in used),need)
                if ts is not None:
                    found=dict(q=q,odd=odd,need=need,max=m,a=a,core=[x%q for x in core],
                               host=[x%q for x in host],triples=ts)
                    break
            if found: break
        assert found
        print(json.dumps(found))
