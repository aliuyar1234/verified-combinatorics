"""Connect the verified root lookup and the orbit classification to the targets."""
from pathlib import Path
import argparse,json
from certify_orbits import table


def generate(base,slots,k):
    directory=base/f'Terminal{k}'
    directory.mkdir(parents=True,exist_ok=True)
    root='cap2Root' if k==2 else 'unrestrictedRoot'
    imports='import RyserConjecture.Orbit.Data\nimport RyserConjecture.'+('CapTwoRoots' if k==2 else 'QuotientRoots.Lookup')
    common=[imports,'namespace RyserConjecture.Replay','set_option maxRecDepth 100000']
    if k==2:
        common+=['private def capSlots : SeedTable := '+table(slots),'def terminalSlot2 (i : Nat) := capSlots.read i']
    else:common+=['def terminalSlot4 (i : Nat) := i']
    check=(f'(!(A.all fun x => permits 2 A x) || A == ({root} (terminalSlot{k} i)).board)' if k==2 else
           f'(A == ({root} (terminalSlot{k} i)).board)')
    common += [f'def terminalCheck{k} (i : Nat) :=\n  let A := finishedBoard (orbitBoard6 i)\n  {check}',
               'end RyserConjecture.Replay']
    (directory/'Data.lean').write_text('\n\n'.join(common)+'\n')
    groups=[]
    for start in range(0,5919,512):
        end=min(5919,start+512)
        grp=f'Group{start}';groups.append((grp,start,end))
        out=[f'import RyserConjecture.Terminal{k}.Data','namespace RyserConjecture.Replay',
             'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
        for a in range(start,end,32):
            out.append(f'private theorem block{a} : ((List.range {min(32,end-a)}).all fun j => terminalCheck{k} ({a}+j)) = true := by decide +kernel')
        stmt=f'theorem term{k}Group{start} (i : Nat) (lo : {start} ≤ i) (hi : i < {end}) : terminalCheck{k} i = true := by\n'
        for a in range(start,end,32):
            if a+32<end:
                stmt+=f'  by_cases h{a} : i < {a+32}\n  · exact orbitInterval block{a} (by omega) (by omega)\n'
            else:stmt+=f'  exact orbitInterval block{a} (by omega) (by omega)'
        (directory/f'{grp}.lean').write_text('\n\n'.join(out+[stmt,'end RyserConjecture.Replay'])+'\n')
    out=['import RyserConjecture.Orbit.Classification\n'+'\n'.join(f'import RyserConjecture.Terminal{k}.{g}' for g,_,_ in groups),'namespace RyserConjecture','open Replay']
    stmt=f'private theorem checkedAll (i : Nat) (hi : i < 5919) : terminalCheck{k} i = true := by\n'
    for g,a,b in groups:
        if b<5919:stmt+=f'  by_cases h{a} : i < {b}\n  · exact term{k}{g} i (by omega) h{a}\n'
        else:stmt+=f'  exact term{k}{g} i (by omega) hi'
    out.append(stmt)
    stmt=f'private theorem closeModel (M : Model 6 {k} []) : False := by\n  obtain ⟨i,hi,⟨S⟩⟩ := projectedSeedClassification M\n'
    if k==2:
        stmt+='  exact rootTest_sound _ (cap2Root (terminalSlot2 i)) (checkedAll i hi) S'
    else:
        stmt+='  have h : finishedBoard (orbitBoard6 i) = (unrestrictedRoot i).board := beq_iff_eq.mp (checkedAll i hi)\n  exact (unrestrictedRoot i).closed (h ▸ S)'
    out.append(stmt)
    if k==2:
        out+=['''theorem six_overlap_two_cover (H : PartiteHypergraph 6 m) (hi : H.IsIntersecting)
    (cap : ∀ a b, H.edge a ≠ H.edge b → overlap (values H a) (values H b) ≤ 2) :
    H.HasTransversalAtMost 5 := by
  apply Classical.byContradiction
  intro hn
  apply closeModel
  refine ⟨m,H,hi,hn,?_,by simp⟩
  intro a b
  refine ⟨(sixConditions H hi hn a b).1,?_⟩
  by_cases h : H.edge a = H.edge b
  · exact Or.inr (congrArg (fun f => (List.finRange 6).map f) h)
  · exact Or.inl (cap a b h)''']
    else:
        out+=['''theorem Solution.ryser_r6_nu1 : Target_Ryser_r6_nu1 := by
  intro m H hi
  apply Classical.byContradiction
  intro hn
  exact closeModel ⟨m,H,hi,hn,sixConditions H hi hn,by simp⟩''']
    (directory/'Theorem.lean').write_text('\n\n'.join(out+['end RyserConjecture'])+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('moduleDir',type=Path)
    p.add_argument('slots',type=Path,nargs='?',help='representative-to-proof map for cap two')
    p.add_argument('cap',type=int,choices=(2,4))
    a=p.parse_args()
    if a.cap == 2 and a.slots is None:
        p.error('cap two requires a slots file')
    generate(a.moduleDir,json.loads(a.slots.read_text()) if a.cap == 2 else [],a.cap)
