"""Search all Langford parameter classes through defect ten, and validate the affine pairs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
base=Path(__file__).resolve().parent

def expanded(m,pairs,s):
    points=sorted(v for a,b in pairs[:4] for v in (a,b))
    shift=lambda v:v+s*sum(p<v for p in points)
    for a,b in pairs[:4]:
        for j in range(s+1):
            yield shift(a)+j,shift(b)+s-j
    for a,b in pairs[4:]:
        yield shift(a),shift(b)

def find(job):
    d,res=job
    hooked=int(res not in ([0,1] if d%2 else [0,3]))
    for m in range(2*d-1,49):
        if m%4!=res or m<8:
            continue
        p=subprocess.run([str(base/'langford_templates'),str(d),str(m),str(hooked),'12000000'],
            capture_output=True,text=True)
        if p.returncode:
            continue
        fields=p.stdout.split()
        pairs=[tuple(map(int,a.split(','))) for a in fields[3:]]
        for s in range(101):
            t=m+4*s
            data=list(expanded(m,pairs,s))
            locs=set(range(2*t+hooked))-({2*t-1} if hooked else set())
            assert sorted(a for ab in data for a in ab)==sorted(locs)
            assert sorted(b-a for a,b in data)==list(range(d,d+t))
        return p.stdout.strip()
    return f'MISS {d} {res}'

if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=4) as pool:
        for line in pool.map(find,[(d,r) for d in range(3,11) for r in range(4)]):
            print(line,flush=True)
