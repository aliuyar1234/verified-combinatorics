import AntimagicTrees.FourAtCenter

namespace AntimagicTrees

/-- Among four degree-two vertices, one can be the root and one can be
isolated from both other nonroot sites. Only the latter two may be adjacent. -/
theorem choose_four_root {n} (T : FinTree n) (count : T.deg2Count=4) :
    ∃ r a b c : Fin n, [r,a,b,c].Nodup ∧ T.adj c a=false ∧ T.adj c b=false ∧
      (children T r r).length=2 ∧
      ∀ v, (children T r v).length=1 ↔ v=a ∨ v=b ∨ v=c := by
  obtain ⟨w,x,y,z,nd,names⟩ := four_names T count
  let d := depth T w
  have deepest : ∃ c i j k, [c,i,j,k].Perm [w,x,y,z] ∧ d i≤d c ∧ d j≤d c ∧ d k≤d c := by
    by_cases h : d x≤d w ∧ d y≤d w ∧ d z≤d w
    · exact ⟨w,x,y,z,.refl _,h⟩
    by_cases h' : d w≤d x ∧ d y≤d x ∧ d z≤d x
    · exact ⟨x,w,y,z,.swap _ _ _,h'⟩
    by_cases h'' : d w≤d y ∧ d x≤d y ∧ d z≤d y
    · exact ⟨y,w,x,z,(List.Perm.swap ..).trans ((List.Perm.swap ..).cons _),h''⟩
    exact ⟨z,w,x,y,(List.Perm.swap ..).trans (((List.Perm.swap ..).trans
      ((List.Perm.swap ..).cons _)).cons _),by omega⟩
  obtain ⟨c,i,j,k,P,di,dj,dk⟩ := deepest
  have sep := P.symm.nodup nd
  simp at sep
  have up v (le : d v≤d c) (near : T.adj c v=true) : parent T w c=v := by
    rcases adjacent_orientation T w c v near with h | h
    · exact h.1
    · exact False.elim (Nat.not_lt_of_ge le h.2)
  have shape : ∃ r a b, [c,r,a,b].Perm [c,i,j,k] ∧ T.adj c a=false ∧ T.adj c b=false := by
    cases hi : T.adj c i <;> cases hj : T.adj c j <;> cases hk : T.adj c k
    all_goals first | exact ⟨i,j,k,.refl _,hj,hk⟩
                    | exact ⟨j,i,k,(List.Perm.swap ..).cons _,hi,hk⟩
                    | exact ⟨k,i,j,((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)).cons _,hi,hj⟩
                    | grind
  obtain ⟨r,a,b,S,ca,cb⟩ := shape
  have ordered := S.trans P
  have nodup := ordered.symm.nodup nd
  have sites v : T.deg v=2 ↔ v=c ∨ v=r ∨ v=a ∨ v=b := by
    have eq := ordered.mem_iff (a:=v)
    simp at eq
    exact (names v).trans eq.symm
  have root := degree_children T r r
  simp at root nodup
  have dr := (sites r).2 (by simp)
  refine ⟨r,a,b,c,by simp; grind,ca,cb,by omega,?_⟩
  intro v
  have de := degree_children T r v
  have sv := sites v
  by_cases vr : v=r
  · subst v; simp at de; grind
  · simp [vr] at de sv; omega

end AntimagicTrees
