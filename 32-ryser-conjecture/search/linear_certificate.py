"""Build the linear rank-six certificate from all six-row rainbow prefixes."""
from itertools import permutations, product
from argparse import ArgumentParser
from mask_certificates import lean_row,lean_board
from certify_seeds import covering_query,query_literal
from forcing import patterns
from pathlib import Path


def rows_after(rows):
    n=len(rows)
    opts=[sorted({x[i] for x in rows}|{n}) for i in range(4)]
    return [c+(n,n) for c in product(*opts)
            if all(sum(a==b for a,b in zip(c,x))==1 for x in rows)]


def orbit(seed):
    # For each row/part ordering, record the maps back to this representative.
    for perm in permutations(range(6)):
        by_col=[]
        for i in range(4):
            names={}
            for j,t in enumerate(perm):
                names.setdefault(seed[t][i],j)
            by_col.append(names)
        for order in permutations(range(4)):
            rows=tuple(tuple(by_col[i][seed[t][i]] for i in order)+(j,j)
                       for j,t in enumerate(perm))
            labels=[by_col[i] for i in order]+[{v:j for j,v in enumerate(perm)}]*2
            yield rows,(order+(4,5),labels)


def canonical(seed):
    # Dense names in first-occurrence order, needed by the root query search.
    names=[{} for _ in range(6)]
    return [tuple(m.setdefault(v,len(m)) for m,v in zip(names,row)) for row in seed]


def proof_template(seed):
    def mask_leaf(rows):
        try:
            return covering_query(rows,1)
        except ValueError:
            return None
    q=mask_leaf(seed)
    if q is not None:
        return q,{}
    for i in range(4):
        q=[(i,v) for v in sorted({x[i] for x in seed})]
        if len(q)>5: continue
        kids={}
        for x in patterns(seed,1):
            if any(x[c]==v for c,v in q): continue
            leaf=mask_leaf(seed+[x])
            if leaf is None: break
            kids[x]=leaf
        else:
            return q,kids
    raise ValueError('no two-step certificate')


def generate(dest):
    reps={}
    n=0
    def leaf(rows):
        nonlocal n
        n+=1
        rows=tuple(rows)
        if rows not in reps:
            seed=canonical(rows)
            q,kids=proof_template(seed)
            for key,iso in orbit(seed):
                reps[key]=(q,kids,iso)
        q,kids,(order,maps)=reps[rows]
        def rename(q,maps):
            return [(order.index(i),maps[order.index(i)][v]) for i,v in q]
        qr=rename(q,maps)
        children=[]
        for x,leafq in kids.items():
            # Any unused lower-numbered label and the fresh label describe the
            # same equality pattern. Include all of them for maskCheck.
            options=[]
            for i,mapping in enumerate(maps):
                v=x[order[i]]
                options.append([mapping[v]] if v in mapping else
                    [j for j in range(max(mapping.values())+2) if j not in mapping.values()])
            for y in product(*options):
                extended=[m|{x[order[i]]:y[i]} for i,m in enumerate(maps)]
                children.append(f'({lean_row(y)},.node {query_literal(rename(leafq,extended))} [])')
        return f'.leaf (.node {query_literal(qr)} [{",".join(children)}])'

    decl=['import RyserConjecture.Rainbow','namespace RyserConjecture.Replay',
          'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    segments=0
    def walk(rows):
        nonlocal segments
        if len(rows)==6: return leaf(rows),1
        kids=[walk(rows+[x]) for x in rows_after(rows)]
        term='.next ['+','.join(v for v,_ in kids)+']'
        size=1+sum(c for _,c in kids)
        if size>=24 or not rows:
            b=lean_board(rows)
            f=6-len(rows)
            name='rainbowClosed' if not rows else f'rainbowSegment{segments}'
            vis='theorem' if not rows else 'private theorem'
            decl.append(f'{vis} {name} : ¬ RainbowModel {f} {b} :=\n'+
                        f'  rainbowCheck_sound {f} _ ({term}) (by decide +kernel)')
            segments+=1
            return f'.known {f} {b} {name}',1
        return term,size
    walk([])
    decl.append('end RyserConjecture.Replay')
    dest.write_text('\n\n'.join(decl)+'\n')
    print('labeled seeds',n,'segments',segments,flush=True)

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('dest',type=Path)
    generate(p.parse_args().dest)
