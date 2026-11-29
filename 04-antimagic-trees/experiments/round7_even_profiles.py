"""Check the additional width-two layouts when a leaf-supporting branch loses a leaf."""
from round7_small_catalog import catalog, reuse, verify
from round7_small_profiles import full_assignment
from round6_abstract_profiles import capacity, profiles, find


def cases(q):
    for key in profiles():
        if max(w for _,w in key)!=2:continue
        base=capacity(key,())
        for t in range((q-1-sum(w for _,_,w in base))//3+1):
            delta=q-1-sum(w for _,_,w in base)-3*t
            if delta%2==0:
                p=delta//2
                yield key,p,t,base+((-1,(),2),)*p+((-1,(),3),)*t


SPECIAL={
  (((1,1),2),((1,1),2)): ((1,-1,3,-3),(2,3,1,0),((1,-1),(2,),(-2,),(3,-3),(-4,),(4,))),
  (((1,),2),)*4: ((1,4,-2,-5),(1,2,3,0),((1,-1),(3,),(4,-4),(-6,),(-2,2),(-3,),(-5,5),(6,)))
}


def large_witness(key,spare):
    rows=capacity(key,(spare,spare))
    if key in SPECIAL:
        vals,perm,blocks=SPECIAL[key]
        data=blocks+((),())
        e=sum(map(len,data))//2
    else:
        e,vals,perm,blocks=find(rows)
        data=tuple(b for _,_,b in blocks)
    blocks=tuple((o,p,b) for (o,p,_),b in zip(rows,data,strict=True))
    return e,vals,perm,blocks


if __name__=='__main__':
    table=catalog()
    bad=(((1,3),2),)
    for q in range(9,56,2):
        count=0
        for key,p,t,rows in cases(q):
            if key==bad:continue
            w=reuse(q,rows,table) or full_assignment(q,rows)
            if not w:
                assert key==(((4,),2),) and (q,p,t) in [(13,0,2),(19,0,4)]
                print('four-chain cut required',q,p,t,flush=True)
            else:verify(q,rows,w);count+=1
        print(q,count,flush=True)
    from itertools import combinations
    for around_root in combinations(range(4),2):
        top=[5,6,7,9]
        sums=[8+sum(top[i] for i in around_root),
              8+sum(top[i] for i in range(4) if i not in around_root),
              *(x+i+1 for i,x in enumerate(top)),1,2,3,4]
        assert len(set(sums))==10
    for key in profiles():
        if max(w for _,w in key)==2 and key!=bad:
            for spare in (2,3):
                rows=capacity(key,(spare,spare))
                e,vals,perm,blocks=large_witness(key,spare)
                data=tuple(b for _,_,b in blocks)
                assert sorted(x for row in data for x in row)==list(range(-e,0))+list(range(1,e+1))
                for (owner,pins,width),row in zip(rows,data,strict=True):
                    assert all(vals[i] in row for i in pins)
                    assert len(row)<=width and width-len(row)!=1
                    if owner>=0:assert vals[owner]+sum(row)==vals[perm[owner]]
                    else:assert sum(row)==0
                print('large',key,spare,e,flush=True)
    print('Order-10 double star checked for all six assignments of the four sites to two branches.')
