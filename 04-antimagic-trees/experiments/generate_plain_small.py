from pathlib import Path
from constructions import packing
base=Path(__file__).resolve().parents[1]
out=['import AntimagicTrees.AllCores','','namespace AntimagicTrees','',
     'def fullPacking (q : Nat) : Prop := ∃ ts : List IndexTriple, ts.length=((q-1)/2)/3 ∧',
     '  (ts.flatMap tripleIndices).Nodup ∧ ∀ p ∈ ts, admissible q p=true','',
     'theorem small_full_packing (q : Nat) (h : q≤25) (odd : q%2=1) : fullPacking q := by']
for q in range(1,26,2):
    k=(q-1)//2
    ts=packing(q,tuple(range(1,k+1)),k//3)
    assert ts is not None
    t='['+','.join('('+','.join(map(str,p))+')' for p in ts)+']'
    out+=[f'  by_cases h : q={q}',f'  · subst q; exact ⟨{t},by decide,by decide,by decide⟩']
out+=['  omega','','end AntimagicTrees','']
(base/'lean/AntimagicTrees/FullPackingSmall.lean').write_text('\n'.join(out))
