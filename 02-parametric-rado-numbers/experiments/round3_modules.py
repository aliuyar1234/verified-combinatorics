"""Emit one replay module per residue and one exact theorem per complete slice."""
from pathlib import Path
from math import gcd
import sys

root=Path(__file__).resolve().parents[1]/'lean/RadoNumbers'
words='zero one two three four five six seven eight nine ten'.split()
def emit_residue(b,r,start,path):
    mod='Slice'+words[b].title()+words[r].title()
    (root/(mod+'.lean')).write_text(f'''import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem {words[b]}_{words[r]}_core : Forces {b} {start} {b} := by
  symbolic_abb "Certificates/{path.name}"

end RadoNumbers.Symbolic
''')
    return mod

def emit(b):
    lo={6:11,7:11,8:13,9:14,10:17}[b]
    rs=[r for r in range(b) if gcd(r,b)==1]
    mods=[]
    starts={}
    for r in rs:
        path,=[p for p in (root/'Certificates').glob(f'abb_symbolic_{b}_{b}_*.json') if int(p.stem.split('_')[-1])%b==r]
        start=int(path.stem.split('_')[-1])
        starts[r]=start
        mods.append(emit_residue(b,r,start,path))
    small=sorted(a for r in rs for a in range(lo,starts[r]) if a%b==r)
    name=words[b]
    s='import RadoNumbers.Conj11Lower\n'+''.join(f'import RadoNumbers.{m}\n' for m in mods)+'\nnamespace RadoNumbers\n\n'
    if small:
        typ=' ∨ '.join(f'a={a}' for a in small)
        s+=f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem small_upper {{a : Nat}} (h : {typ}) :
    RadoUpperBound3 a {b} {b} (a^3+a^2+{2*b+1}*a+1) := by
'''
        s+=('  rcases h with '+' | '.join(['rfl']*len(small))+'\n') if len(small)>1 else '  subst a\n'
        for a in small:
            pref='  · ' if len(small)>1 else '  '
            pad='    ' if len(small)>1 else '  '
            s+=pref+'intro col\n'+pad+'apply Classical.byContradiction\n'+pad+'intro hno\n'+pad+f'rado_refute hno using (include_str "Certificates/abb_{a}_{b}.json")\n'
    s+=f'''
/-- Exact value on every admissible coefficient of the b={b} slice. -/
theorem exact_abb_b_{name} {{a : Nat}} (ha : {lo}≤a) (hc : Nat.gcd a {b}=1) :
    IsRadoNumber3 a {b} {b} (a^3+a^2+{2*b+1}*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a {b} hc (by decide) (by omega) (by omega),?_⟩
  have hg : Nat.gcd (a%{b}) {b}=1 := by rwa [← Nat.gcd_rec,Nat.gcd_comm]
'''
    for r in range(b):
        if gcd(r,b)==1: continue
        s+=f'  have h{r} : a%{b}≠{r} := by intro h; rw [h] at hg; contradiction\n'
    s+='  have residues : '+' ∨ '.join(f'a%{b}={r}' for r in rs)+' := by omega\n'
    s+='  rcases residues with '+' | '.join(['h']*len(rs))+'\n'
    for r in rs:
        start=starts[r]
        s+=f'  · by_cases enough : {start}≤a\n'
        s+=f'    · have eqn : {b}*((a-{start})/{b})+{start}=a := by omega\n'
        s+=f'      exact eqn ▸ Symbolic.upper_of_forces Symbolic.{name}_{words[r]}_core ((a-{start})/{b})\n'
        s+='    · '+('exact small_upper (by omega)' if any(a%b==r for a in small) else 'omega')+'\n'
    (root/('Slice'+name.title()+'.lean')).write_text(s+'\nend RadoNumbers\n')
if __name__=='__main__':
    for k in sys.argv[1:]:
        if ',' not in k: emit(int(k)); continue
        b,start=map(int,k.split(','))
        emit_residue(b,start%b,start,root/'Certificates'/f'abb_symbolic_{b}_{b}_{start}.json')
