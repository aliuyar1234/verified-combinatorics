"""Turn the two concrete census certificates into Lean lemmas for arbitrarily named vertices."""
from pathlib import Path
base=Path(__file__).resolve().parents[1]
out=['import AntimagicTrees.Nonadjacent','','namespace AntimagicTrees','',
     'def elevenArity (r a b x y v : Fin 11) : Nat :=',
     '  if v=r then 2 else if v=a ∨ v=b then 1 else if v=x ∨ v=y then 3 else 0','']
for name,rows,g,pi,py in [
    ('fork',[[5,1],[7],[6],[3,9,8],[4,2,10]],[0,5,1,7,6],['y','b','x','a','r'],'b'),
    ('stack',[[10,2],[1],[8],[5,7,3],[9,4,6]],[0,10,2,1,5],['x','r','a','y','b'],'x')]:
    names=['r','a','b','x','y']
    es='['+','.join(f'({v},{l})' for v,l in zip(names,rows))+']'
    marks='['+','.join(f'({v},{l})' for v,l in zip(names[1:],g[1:]))+']'
    out += [f'theorem eleven_{name} (T : FinTree 11) (r a b x y : Fin 11)',
        '    (nd : [r,a,b,x,y].Nodup) (sizes : ∀ v, (children T r v).length=elevenArity r a b x y v)',
        f'    (pa : parent T r a=r) (pb : parent T r b=r) (px : parent T r x=a) (py : parent T r y={py}) :',
        '    IsEdgeGraceful T := by',
        '  simp at nd',
        f'  let es : List (Fin 11 × List Nat) := {es}', '  let B := putBlocks es',
        '  have value (v : Fin 11) : B v = '+ ' '.join(f'if v={n} then {l} else' for n,l in zip(names,rows)) +' [] := by',
        '    simp only [B,es,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil]',
        '    split <;> repeat\' split <;> grind',
        '  have len (v) : (children T r v).length=(B v).length := by',
        '    rw [sizes,value]; unfold elevenArity; grind',
        '  have perm : ((List.finRange 11).flatMap B).Perm ((List.range 10).map (·+1)) := by',
        '    apply (putBlocks_perm es).trans',
        f'    change {sum(rows,[])}.Perm [1,2,3,4,5,6,7,8,9,10]',
        '    apply (List.perm_ext_iff_of_nodup (by decide) (by decide)).2',
        '    intro i; simp; omega',
        f'  let marks : List (Fin 11 × Nat) := {marks}',
        '  have markedVertices : (marks.map Prod.fst).Nodup := by simp [marks]; grind',
        '  have belong (p) (hp : p ∈ marks) : p.1≠r ∧ p.2 ∈ B (parent T r p.1) := by',
        '    simp [marks] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [pa,pb,px,py,value] <;> grind',
        '  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len perm marks markedVertices (by simp [marks]) belong',
        '  have gr := hg.1']
    for v,l in zip(names[1:],g[1:]):
        out += [f'  have g{v} : (g {v}).val={l} := fixed ({v},{l}) (by simp [marks])']
    out+= ['  let move (v : Fin 11) := '+' '.join(f'if v={n} then {dest} else' for n,dest in zip(names,pi))+' v',
           '  have inj (u v) (e : move u=move v) : u=v := by unfold move at e; repeat\' split at e <;> grind',
           '  have residue (v) : rootedSum T r g v % 11 = (g (move v)).val := by',
           '    have eq := (blocks v).sum_nat',
           '    change ((g v).val + ((children T r v).map (fun w => (g w).val)).sum)%11 = _',
           '    rw [eq,value]; unfold move',
           '    by_cases vr : v=r','    · subst v; grind',
           '    by_cases va : v=a','    · subst v; grind',
           '    by_cases vb : v=b','    · subst v; grind',
           '    by_cases vx : v=x','    · subst v; grind',
           '    by_cases vy : v=y','    · subst v; grind',
           '    simp [vr,va,vb,vx,vy,Nat.mod_eq_of_lt (g v).isLt]',
           '  exact (edgeGraceful_iff_rooted T r).2 ⟨g,hg,fun u v e => inj u v (hg.2.1 _ _',
           '    (Fin.ext (by rwa [← residue,← residue])))⟩','']
out+=['end AntimagicTrees','']
(base/'lean/AntimagicTrees/ElevenCertificates.lean').write_text('\n'.join(out))
