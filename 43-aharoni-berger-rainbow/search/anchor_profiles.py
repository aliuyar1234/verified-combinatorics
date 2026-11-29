"""Enumerate anchor shapes modulo row and shore relabelings, then run the cover search."""
import argparse
from itertools import combinations, permutations
from pathlib import Path
import subprocess


def signature(left, right, m):
    # Contract each diagonal edge to one vertex. A left external vertex is
    # a source and a right external vertex a sink. Keep their types distinct.
    edges = {x if x < m else -1-x: y for x,y in zip(left,right)}
    seen = set()
    components = []
    for x in edges.keys() - set(edges.values()):
        end, length = x, 0
        while end in edges:
            seen.add(end)
            end, length = edges[end], length+1
        components.append(('path',x < 0,end >= m,length))
    for x in edges:
        if x in seen:
            continue
        end, length = x, 0
        while end not in seen:
            seen.add(end)
            end, length = edges[end], length+1
        components.append(('cycle',length))
    return tuple(sorted(components))


def profiles(mode):
    m, n = {'mixed': (6,4), 'offboard': (7,5), 'all-six': (7,5),
            'mixed7': (7,5), 'offboard7': (8,6)}[mode]
    result = {}
    for a in range(m-n,n+1):
        left = tuple(range(a)) + tuple(range(m,m+n-a))
        for b in range(m-a,n+1):
            if mode in ('offboard','offboard7') and a==b==n:
                continue
            # The union of the two named supports must cover the diagonal.
            for both in combinations(range(a),a+b-m):
                right = (*both,*range(a,m),*range(m,m+n-b))
                for r in permutations(right):
                    if mode in ('mixed','mixed7') and any(x==y and x<m for x,y in zip(left,r)):
                        continue
                    result.setdefault(signature(left,r,m),(left,r))
    return result.values()


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['mixed','offboard','all-six','mixed7','offboard7'])
    parser.add_argument('program',type=Path)
    parser.add_argument('--nodes',type=int,help='maximum visited states per order-seven profile')
    args=parser.parse_args()
    probe=args.mode in ('mixed7','offboard7')
    if probe != (args.nodes is not None) or (probe and args.nodes < 1):
        parser.error('order-seven probes require a positive --nodes limit')
    capped = 0
    total = count = depth = 0
    program = args.program.resolve()
    mode = 'six' if args.mode in ('offboard','all-six') else args.mode
    labels = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ'
    for left,right in profiles(args.mode):
        cli=[program,mode,''.join(labels[x] for x in left),''.join(labels[y] for y in right)]
        if probe:
            cli.append(str(args.nodes))
        line=subprocess.check_output(cli,text=True).strip()
        print(line,flush=True)
        _,_,nodes,height,*status=line.split()
        capped += status == ['capped']
        total+=int(nodes)
        depth=max(depth,int(height))
        count+=1
    summary=f'{args.mode}: {count} profiles, {total} states, maximum depth {depth}'
    if probe:
        summary+=f', {count-capped} closed, {capped} capped'
    print(summary)
