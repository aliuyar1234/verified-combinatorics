"""AAB endpoint check with lazy addition of genuine equation triples.
Each step examines bitset reflections, avoiding a quadratic list of clauses.
Run the multiples-of-a-or-b subgraph first. UNSAT there proves full UNSAT.
"""
import argparse
import json
import random
from pysat.solvers import Cadical195


def check(a,b,full,rounds,seed,budget,progressions=False,anchor=False):
    n=a**3*b
    rng=random.Random(seed)
    vs=[v for v in range(1,n+1) if full or v%a==0 or v%b==0]
    ids={v:i for i,v in enumerate(vs)}
    def lit(v,c):
        return 3*ids[v]+c+1
    def forbid(s,x,y,z,c):
        s.add_clause(list({-lit(v,c) for v in (x,y,z)}))
    with Cadical195() as s:
        for v in vs:
            s.add_clause([lit(v,c) for c in range(3)])
            if progressions:
                for c,d in ((0,1),(0,2),(1,2)):
                    s.add_clause([-lit(v,c),-lit(v,d)])
        if progressions:
            # Every solution-free coloring needs all three colors on each
            # scaled pair of progressions (solution_of_two_colors_on_progressions).
            for q in range(1,a*a+1):
                group={q*b*i for i in range(1,a+1)} | {q*a*j for j in range(1,b+1)}
                for c in range(3):
                    s.add_clause([lit(v,c) for v in sorted(group)])
                for i in range(1,a+1):
                    for j in range(i,min(a,b-i)+1):
                        for c in range(3): forbid(s,q*b*i,q*b*j,q*a*(i+j),c)
                for c in range(3): forbid(s,2*q*a,(b-2)*q*a,q*a*a,c)
        anchor_y=a*a*b*(b-a)
        if anchor:
            # x=z=n, y=a²b(b-a) form a solution, so those colors differ.
            for c in range(3): forbid(s,n,anchor_y,n,c)
            s.add_clause([lit(n,0)])
            s.add_clause([lit(anchor_y,1)])
        else:
            s.add_clause([lit(vs[0],0)])
        # Seed diagonal edges and pairs of multiples of b with simple splits.
        for u in range(1,n//a+1):
            z=a*u
            total=b*u
            xs={total//2, total//2-1, total//2-b}
            for i in range(1,4):
                xs.update([b*i,a*i,b*(u//2-i),a*(total//(2*a)-i)])
            for x in xs:
                y=total-x
                if x in ids and y in ids:
                    for c in range(3):
                        forbid(s,x,y,z,c)
        inv=pow(a,-1,b)
        def phase(v):
            if v%(a*a)==0:
                q=v//(a*a)
                r=inv*q%b
                red=2*q<a*b if r==0 else q<a*r or (q==a*r and a<=r)
                return 1 if red else 2
            if v%a==0:
                return 0
            return 1 if 2*(v%a)<a else 2
        rename={phase(anchor_y):1} if anchor else {phase(vs[0]):0}
        for c in range(3):
            if c not in rename: rename[c]=next(i for i in range(3) if i not in rename.values())
        s.set_phases([lit(v,c) if c==rename[phase(v)] else -lit(v,c) for v in vs for c in range(3)])
        for step in range(rounds):
            s.conf_budget(budget)
            result=s.solve_limited()
            if result is None:
                return dict(a=a,b=b,n=n,vertices=len(vs),full=full,rounds=step+1,result="UNKNOWN",conflict_budget=budget)
            if not result:
                return dict(a=a,b=b,n=n,vertices=len(vs),full=full,rounds=step+1,result="UNSAT")
            assigned=set(s.get_model())
            col={v:next(c for c in range(3) if lit(v,c) in assigned) for v in vs}
            size=(n+8)//8
            forward=[bytearray(size) for _ in range(3)]
            backward=[bytearray(size) for _ in range(3)]
            for v,c in col.items():
                forward[c][v//8]|=1<<(v%8)
                w=n-v
                backward[c][w//8]|=1<<(w%8)
            f=[int.from_bytes(arr,'little') for arr in forward]
            rev=[int.from_bytes(arr,'little') for arr in backward]
            added=0
            for u in range(1,n//a+1):
                z=a*u
                c=col[z]
                shift=b*u-n
                bad=f[c] & (rev[c]<<shift if shift>=0 else rev[c]>>(-shift))
                if not bad:
                    continue
                # Sample around several pivot points, retaining the least witness.
                for pivot in [0]+[rng.randrange(1,b*u) for _ in range(8)]:
                    tail=bad>>pivot
                    if tail:
                        x=pivot+(tail & -tail).bit_length()-1
                        y=b*u-x
                        assert col[x]==col[y]==col[z]
                        for color in range(3):
                            forbid(s,x,y,z,color)
                        added+=1
            if not added:
                result=dict(a=a,b=b,n=n,vertices=len(vs),full=full,rounds=step+1,result="SAT")
                if full:
                    result["coloring"]="".join(str(col[v]) for v in vs)
                return result
    return dict(a=a,b=b,n=n,full=full,rounds=rounds,result="UNKNOWN")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("pairs",nargs="+")
    p.add_argument("--rounds",type=int,default=150)
    p.add_argument("--full",action="store_true")
    p.add_argument("--budget",type=int,default=10000)
    p.add_argument("--progressions",action="store_true")
    p.add_argument("--anchor",action="store_true")
    args=p.parse_args()
    for pair in args.pairs:
        a,b=map(int,pair.split(","))
        result=check(a,b,args.full,args.rounds,456,args.budget,args.progressions,args.anchor)
        result["progressions"]=args.progressions
        result["anchor"]=args.anchor
        print(json.dumps(result),flush=True)
