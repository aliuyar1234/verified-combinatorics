"""Translate Meng's deposited primary witnesses into ordinary kernel-checked terms."""
import json
from pathlib import Path

base=Path(__file__).resolve().parents[1]
table=json.loads((base/'ref/anc/data/shape_packing_witnesses.json').read_text())['witnesses']
names=['[3,K]','[4,K]','[5,K]','{2}u[7,K]']
lines=['import AntimagicTrees.Packing','','namespace AntimagicTrees','',
       '-- Generated from the archived witnesses by experiments/generate_packing_proofs.py.',
       'set_option maxRecDepth 10000','set_option maxHeartbeats 4000000','']
for q in range(27,302,2):
    lines += [f'private theorem pack{q} (sh : ResidualShape) : ∃ ts, maximumPacking {q} sh ts := by',
              '  cases sh']
    for name in names:
        triples=table[name][str(q)]
        used=[v for tr in triples for v in tr]
        assert len(used)==len(set(used))
        assert all(a<b<c and (a+b==c or a+b+c==q) for a,b,c in triples)
        terms=','.join('('+','.join(map(str,tr))+')' for tr in triples)
        lines.append('  · exact ⟨['+terms+'], maximumPacking_of_mask (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩')
    lines.append('')
lines+=['/-- A maximum packing in each primary shape for every odd order from 27 through 301. -/',
        'theorem finite_primary_packings (q : Nat) (lo : 27 ≤ q) (hi : q ≤ 301)',
        '    (odd : q % 2 = 1) (sh : ResidualShape) : ∃ ts, maximumPacking q sh ts := by',
        ]
for q in range(27,302,2):
    lines += [f'  by_cases eq : q = {q}',f'  · subst q; exact pack{q} sh',f'  have lo : {q+2} ≤ q := by omega']
lines+=['  omega','','end AntimagicTrees','']
(base/'lean/AntimagicTrees/PackingCertificates.lean').write_text('\n'.join(lines))
