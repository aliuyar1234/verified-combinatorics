"""Verify all roots with overlap at most two, reusing the 75 hard certificates."""
import argparse
import json
from pathlib import Path
import subprocess

from mask_certificates import lean_row


def packed(row, tree):
    q, kids = tree
    if len(kids) >= 256 or not q or len(q) > 5 or any(v >= 16 for _, v in q):
        raise ValueError('word capacity')
    q = q + [q[-1]] * (5-len(q))
    root = sum(v << (4*i) for i,v in enumerate(row))
    root |= sum((p+8*v) << (24+7*i) for i,(p,v) in enumerate(q))
    root |= len(kids) << 59
    words = []
    for x, t in kids:
        words.extend(packed(x, t))
    words.append(root)
    return words


def generate(roots, solver, dest):
    base = Path(__file__).parent
    seeds = json.loads((base/'frontier.json').read_text())['2']
    hard = set(json.loads((base/'remaining.json').read_text())['2'])
    freeze = lambda rows: tuple(map(tuple, rows))
    known = {freeze(s['rows']): s['id'] for s in seeds if s['id'] in hard}
    code = ['import RyserConjecture.CapTwo', 'import RyserConjecture.RootReplay',
            'namespace RyserConjecture.Replay', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000']
    names = []
    slots = []
    for i, line in enumerate(roots.open()):
        digits = line.split(' ', 1)[0]
        rows = [[int(v) for v in digits[6*j:6*j+6]] for j in range(6)]
        if any(sum(x==y for x,y in zip(a,b))>2 for h,a in enumerate(rows) for b in rows[:h]):
            slots.append(0)
            continue
        slots.append(len(names))
        name = f'rootCapTwo{i}'
        names.append(name)
        board = '['+','.join(lean_row(r) for r in rows)+']'
        if freeze(rows) in known:
            proof = 'reverseRoot (fun M => roundTwoCapTwo_sound _ (by decide +kernel) M)'
        else:
            data = ' '.join(map(str, [i,2,100000,20]+sum(rows,[])))
            run = subprocess.run([solver],input=data,text=True,capture_output=True,check=True)
            _,_,t = run.stdout.split(' ',2)
            words = packed([0]*6,json.loads(t))
            pack = sum(w << (67*j) for j,w in enumerate(words))
            proof = f'packedForcing_sound 2 24 {len(words)} 0x{pack:x} _ [] (by decide +kernel)'
        code.append(f'private def {name} : ExcludedRoot 2 := ⟨{board},{proof}⟩')
    assert len(names)==418 and len(known)==75 and len(slots)==5919
    for start in range(0,len(names),32):
        sub=names[start:start+32]
        code.append(f'private def group{start//32} : Nat → ExcludedRoot 2\n' +
                    ''.join(f'  | {j} => {n}\n' for j,n in enumerate(sub[:-1])) + '  | _ => '+sub[-1])
    code.append('private def cap2Group : Nat → Nat → ExcludedRoot 2\n' +
                ''.join(f'  | {j} => group{j}\n' for j in range((len(names)-1)//32)) +
                f'  | _ => group{(len(names)-1)//32}')
    code.append('def cap2Root (j : Nat) := cap2Group (j/32) (j%32)')
    dest.write_text('\n\n'.join(code+['end RyserConjecture.Replay'])+'\n')
    return slots


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for n in ('roots','solver','dest','slots'):p.add_argument(n,type=Path)
    a=p.parse_args()
    a.slots.write_text(json.dumps(generate(a.roots,a.solver,a.dest)))
