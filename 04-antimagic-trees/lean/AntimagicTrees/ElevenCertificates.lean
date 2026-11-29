import AntimagicTrees.Nonadjacent

namespace AntimagicTrees

def elevenArity (r a b x y v : Fin 11) : Nat :=
  if v=r then 2 else if v=a ∨ v=b then 1 else if v=x ∨ v=y then 3 else 0

theorem eleven_fork (T : FinTree 11) (r a b x y : Fin 11)
    (nd : [r,a,b,x,y].Nodup) (sizes : ∀ v, (children T r v).length=elevenArity r a b x y v)
    (pa : parent T r a=r) (pb : parent T r b=r) (px : parent T r x=a) (py : parent T r y=b) :
    IsEdgeGraceful T := by
  simp at nd
  let es : List (Fin 11 × List Nat) := [(r,[5, 1]),(a,[7]),(b,[6]),(x,[3, 9, 8]),(y,[4, 2, 10])]
  let B := putBlocks es
  have value (v : Fin 11) : B v = if v=r then [5, 1] else if v=a then [7] else if v=b then [6] else if v=x then [3, 9, 8] else if v=y then [4, 2, 10] else [] := by
    simp only [B,es,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    split <;> repeat' split <;> grind
  have len (v) : (children T r v).length=(B v).length := by
    rw [sizes,value]; unfold elevenArity; grind
  have perm : ((List.finRange 11).flatMap B).Perm ((List.range 10).map (·+1)) := by
    apply (putBlocks_perm es).trans
    change [5, 1, 7, 6, 3, 9, 8, 4, 2, 10].Perm [1,2,3,4,5,6,7,8,9,10]
    apply (List.perm_ext_iff_of_nodup (by decide) (by decide)).2
    intro i; simp; omega
  let marks : List (Fin 11 × Nat) := [(a,5),(b,1),(x,7),(y,6)]
  have markedVertices : (marks.map Prod.fst).Nodup := by simp [marks]; grind
  have belong (p) (hp : p ∈ marks) : p.1≠r ∧ p.2 ∈ B (parent T r p.1) := by
    simp [marks] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [pa,pb,px,py,value] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len perm marks markedVertices (by simp [marks]) belong
  have gr := hg.1
  have ga : (g a).val=5 := fixed (a,5) (by simp [marks])
  have gb : (g b).val=1 := fixed (b,1) (by simp [marks])
  have gx : (g x).val=7 := fixed (x,7) (by simp [marks])
  have gy : (g y).val=6 := fixed (y,6) (by simp [marks])
  let move (v : Fin 11) := if v=r then y else if v=a then b else if v=b then x else if v=x then a else if v=y then r else v
  have inj (u v) (e : move u=move v) : u=v := by unfold move at e; repeat' split at e <;> grind
  have residue (v) : rootedSum T r g v % 11 = (g (move v)).val := by
    have eq := (blocks v).sum_nat
    change ((g v).val + ((children T r v).map (fun w => (g w).val)).sum)%11 = _
    rw [eq,value]; unfold move
    by_cases vr : v=r
    · subst v; grind
    by_cases va : v=a
    · subst v; grind
    by_cases vb : v=b
    · subst v; grind
    by_cases vx : v=x
    · subst v; grind
    by_cases vy : v=y
    · subst v; grind
    simp [vr,va,vb,vx,vy,Nat.mod_eq_of_lt (g v).isLt]
  exact (edgeGraceful_iff_rooted T r).2 ⟨g,hg,fun u v e => inj u v (hg.2.1 _ _
    (Fin.ext (by rwa [← residue,← residue])))⟩

theorem eleven_stack (T : FinTree 11) (r a b x y : Fin 11)
    (nd : [r,a,b,x,y].Nodup) (sizes : ∀ v, (children T r v).length=elevenArity r a b x y v)
    (pa : parent T r a=r) (pb : parent T r b=r) (px : parent T r x=a) (py : parent T r y=x) :
    IsEdgeGraceful T := by
  simp at nd
  let es : List (Fin 11 × List Nat) := [(r,[10, 2]),(a,[1]),(b,[8]),(x,[5, 7, 3]),(y,[9, 4, 6])]
  let B := putBlocks es
  have value (v : Fin 11) : B v = if v=r then [10, 2] else if v=a then [1] else if v=b then [8] else if v=x then [5, 7, 3] else if v=y then [9, 4, 6] else [] := by
    simp only [B,es,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    split <;> repeat' split <;> grind
  have len (v) : (children T r v).length=(B v).length := by
    rw [sizes,value]; unfold elevenArity; grind
  have perm : ((List.finRange 11).flatMap B).Perm ((List.range 10).map (·+1)) := by
    apply (putBlocks_perm es).trans
    change [10, 2, 1, 8, 5, 7, 3, 9, 4, 6].Perm [1,2,3,4,5,6,7,8,9,10]
    apply (List.perm_ext_iff_of_nodup (by decide) (by decide)).2
    intro i; simp; omega
  let marks : List (Fin 11 × Nat) := [(a,10),(b,2),(x,1),(y,5)]
  have markedVertices : (marks.map Prod.fst).Nodup := by simp [marks]; grind
  have belong (p) (hp : p ∈ marks) : p.1≠r ∧ p.2 ∈ B (parent T r p.1) := by
    simp [marks] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [pa,pb,px,py,value] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len perm marks markedVertices (by simp [marks]) belong
  have gr := hg.1
  have ga : (g a).val=10 := fixed (a,10) (by simp [marks])
  have gb : (g b).val=2 := fixed (b,2) (by simp [marks])
  have gx : (g x).val=1 := fixed (x,1) (by simp [marks])
  have gy : (g y).val=5 := fixed (y,5) (by simp [marks])
  let move (v : Fin 11) := if v=r then x else if v=a then r else if v=b then a else if v=x then y else if v=y then b else v
  have inj (u v) (e : move u=move v) : u=v := by unfold move at e; repeat' split at e <;> grind
  have residue (v) : rootedSum T r g v % 11 = (g (move v)).val := by
    have eq := (blocks v).sum_nat
    change ((g v).val + ((children T r v).map (fun w => (g w).val)).sum)%11 = _
    rw [eq,value]; unfold move
    by_cases vr : v=r
    · subst v; grind
    by_cases va : v=a
    · subst v; grind
    by_cases vb : v=b
    · subst v; grind
    by_cases vx : v=x
    · subst v; grind
    by_cases vy : v=y
    · subst v; grind
    simp [vr,va,vb,vx,vy,Nat.mod_eq_of_lt (g v).isLt]
  exact (edgeGraceful_iff_rooted T r).2 ⟨g,hg,fun u v e => inj u v (hg.2.1 _ _
    (Fin.ext (by rwa [← residue,← residue])))⟩

end AntimagicTrees
