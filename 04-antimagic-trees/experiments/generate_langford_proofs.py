"""Encode the 32 checked parametric seeds and dispatch on defect and order modulo four."""
from pathlib import Path
base=Path(__file__).resolve().parents[1]
out=['import AntimagicTrees.LangfordTemplates','','namespace AntimagicTrees','',
     '-- The finite certificate for each seed is checked by kernel reduction.',
     'def langfordHook (d t : Nat) : Nat :=',
     '  if (d % 2 = 1 ∧ (t % 4 = 0 ∨ t % 4 = 1)) ∨',
     '      (d % 2 = 0 ∧ (t % 4 = 0 ∨ t % 4 = 3)) then 0 else 1','']
cases=[]
for line in (base/'experiments/langford_templates.txt').read_text().splitlines():
    fields=line.split()
    d,m,h=map(int,fields[:3])
    pairs=[tuple(map(int,p.split(','))) for p in fields[3:]]
    assert len(pairs)==m
    anchors=sorted(x for ab in pairs[:4] for x in ab)
    rank=lambda x:sum(v<x for v in anchors)
    rows=','.join(f'⟨{a},{rank(a)},{b},{rank(b)},{int(i<4)}⟩' for i,(a,b) in enumerate(pairs))
    name=f'seed{d}_{m%4}'
    out += [f'private def {name} (s : Nat) : LangfordMatching {d} ({m}+4*s) {h} :=',
            f'  expandLangford {d} {m} {h} [{rows}]',
            '    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s','']
    cases.append((d,m,h,name))
assert len(cases)==32 and max(m for _,m,_,_ in cases)==26
out+=['/-- All perfect or hooked sequences needed in Meng’s unbounded regime,',
      '    simultaneously for every order at least 20 and each defect from 3 through 7. -/',
      'def largeLangford (d t : Nat) (lo : 3 ≤ d) (hi : d ≤ 7) (ht : 20 ≤ t) :',
      '    LangfordMatching d t (langfordHook d t) := by',
      ]
def dispatch(defects):
    for d in defects:
        out.extend([f'  by_cases hd : d = {d}', '  · subst d'])
        for dd,m,h,name in (c for c in cases if c[0]==d):
            out.extend([f'    by_cases hres : t % 4 = {m%4}',
                    f'    · have order : {m}+4*((t-{m})/4) = t := by omega',
                    f'      have hook : langfordHook {d} t = {h} := by simp [langfordHook,hres]',
                    f'      rw [hook,← order]',
                    f'      exact {name} _'])
        out.extend(['    omega'])

dispatch(range(3,8))
out+=['  omega','',
      '/-- Perfect or hooked matchings for all defects needed by nine-pair cores. -/',
      'def largeLangfordThroughTen (d t : Nat) (lo : 3 ≤ d) (hi : d ≤ 10) (ht : 26 ≤ t) :',
      '    LangfordMatching d t (langfordHook d t) := by',
      '  by_cases old : d ≤ 7',
      '  · exact largeLangford d t lo old (by omega)']
dispatch(range(8,11))
out+=['  omega','','end AntimagicTrees','']
(base/'lean/AntimagicTrees/LangfordFamilies.lean').write_text('\n'.join(out))
