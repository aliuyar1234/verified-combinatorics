"""Verify the small signed gadgets and their residual packings together inside Lean."""
import json
from pathlib import Path
base=Path(__file__).resolve().parents[1]
shapes={'common2':('twoPairs',2),'even':('threePairs',3),'odd':('oppositeTriples',4),'commonOdd':('commonOdd',4),'mixed':('mixed',5)}
out=['import AntimagicTrees.SwapCatalog','','namespace AntimagicTrees','',
     'def pairBudget (sh : GadgetShape) := (excluded sh false).length','',
     'def corePacking (q : Nat) (sh : GadgetShape) (need : Nat) : Prop :=',
     '  ∃ (c : SwapCore) (ts : List IndexTriple), swappedCore q sh c ∧ ts.length = need ∧ (ts.flatMap tripleIndices).Nodup ∧',
     '    ∀ p ∈ ts, admissible q p = true ∧ ∀ x ∈ tripleIndices p, x ∉ c.used ∧ q-x ∉ c.used','']
for line in (base/'experiments/profiles.jsonl').read_text().splitlines():
    r=json.loads(line)
    q=r['q']
    if q>=27: continue
    row=r['row'];sh,budget=shapes[row];need=r['need']
    if r['witness'] is None:
        assert (q,sh,need)==(11,'twoPairs',1)
        core=[1,-1];singles=[2,-2];triples=[];need=0
    else:
        core,singles,triples=r['witness']
    if row=='common2':
        a,b=core;first,second,host=core,[],[]
    elif row=='even':
        a,b=core[0],core[2];first,second,host=core[:2],core[2:],[]
    elif row=='odd':
        a,b=core[0],core[3];first,second,host=core[:3],core[3:],[]
    elif row=='commonOdd':
        a,b=core[:2];first,second,host=core[:3],[],core[3:]
    else:
        a,b=core[0],core[2];first,second,host=core[:2],core[2:5],core[5:]
    c=[a%q,b%q,(b-a)%q,(a-b)%q]
    assert set(s%q for s in singles)==set(c[2:])
    c+= [[x%q for x in group] for group in (first,second,host)]
    cs='⟨'+','.join(str(x).replace(' ','') for x in c)+'⟩'
    ts='['+','.join('('+','.join(map(str,t))+')' for t in triples)+']'
    out+=[f'private theorem cert{q}{sh} : corePacking {q} .{sh} {need} :=',
          f'  ⟨{cs},{ts},by decide,by decide,by decide,by decide⟩','']
out+=['/-- Small-order catalog. One twin-triple slot is unavailable for the two-child',
      '    common-parent row at order eleven. Every other feasible row reaches capacity. -/',
      'theorem small_core_packing (q : Nat) (odd : q%2=1) (upper : q ≤ 25) (sh : GadgetShape)',
      '    (fits : 2*pairBudget sh+1 ≤ q) :',
      '    corePacking q sh (if q=11 ∧ sh=.twoPairs then 0 else ((q-1)/2-pairBudget sh)/3) := by',
      '  cases sh']
for sh,budget in shapes.values():
    out+=[f'  · change 2*{budget}+1 ≤ q at fits']
    for q in range(2*budget+1,26,2):
        out += [f'    by_cases e : q={q}',f'    · subst q; exact cert{q}{sh}']
    out+=['    omega']
out+=['','end AntimagicTrees','']
(base/'lean/AntimagicTrees/SmallCores.lean').write_text('\n'.join(out))
