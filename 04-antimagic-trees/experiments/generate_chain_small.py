import json
from pathlib import Path
base=Path(__file__).resolve().parents[1]
out=['import AntimagicTrees.AdjacentCores','','namespace AntimagicTrees','']
for line in (base/'experiments/adjacent_profiles.jsonl').read_text().splitlines():
    c=json.loads(line);q=c['q'];b=bool(c['odd']);a=c['a']
    data=f"⟨{a},{q-a},{2*a%q},{c['core']},{c['host']}⟩"
    ts='['+','.join('('+','.join(map(str,p))+')' for p in c['triples'])+']'
    out += [f"private theorem chain{q}_{int(b)} : chainSupply {q} {str(b).lower()} :=",
            f'  ⟨{data},{ts},by decide,by decide,by decide,by decide⟩','']
out+=['theorem chain_supply (q : Nat) (odd : q%2=1) (b : Bool)',
      '    (fits : 2*pairBudget (chainShape b)+1≤q) : chainSupply q b := by',
      '  by_cases hi : q≤25','  · cases b']
for b,k in [(False,2),(True,4)]:
    out += [f'    · change {2*k+1} ≤ q at fits']
    for q in range(2*k+1,26,2):
        out += [f'      by_cases e : q={q}',f'      · subst q; exact chain{q}_{int(b)}']
    out += ['      omega']
out+=['  · exact large_chain_supply (by omega) odd b','','end AntimagicTrees','']
(base/'lean/AntimagicTrees/ChainSupply.lean').write_text('\n'.join(out))
