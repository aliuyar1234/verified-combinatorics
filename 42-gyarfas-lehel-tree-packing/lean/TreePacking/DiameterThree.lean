import TreePacking.DoubleStars

namespace TreePacking.DiameterThree
open HalfPacking

private def edgeKey {k} (u v : Fin k) := if u<v then (u,v) else (v,u)

private theorem sameKey {k} {u v x y : Fin k} (h : edgeKey u v = edgeKey x y) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  unfold edgeKey at h
  split at h <;> split at h <;> simp_all

private theorem memberKey {k} {t : FinGraph k} {u v : Fin k} (e : t.adj u v = true) :
    edgeKey u v ∈ Catalog.edges t := by
  have ne : u≠v := by rintro rfl; simp [t.loopless] at e
  have aux (x y : Fin k) (lt : x<y) (h : t.adj x y = true) : (x,y) ∈ Catalog.edges t :=
    List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [lt,h,← Fin.lt_def]⟩,rfl⟩⟩
  by_cases lt : u<v
  · simpa [edgeKey,lt] using aux u v lt e
  · have lt' : v<u := by omega
    have vu := aux v u lt' (by rwa [t.symm])
    simpa [edgeKey,lt] using vu

/-- A decreasing parent edge at every vertex except the root exhausts the
    tree's edge budget. Consequently every edge joins a vertex to its parent. -/
private theorem allParent {k} {t : FinGraph k} (tree : t.IsTree) (root : Fin k)
    (depth : Fin k → Nat) (p : Fin k → Fin k)
    (parent : ∀ v, v≠root → t.adj v (p v) = true ∧ depth (p v)<depth v)
    {u v} (e : t.adj u v = true) : (u≠root ∧ p u=v) ∨ (v≠root ∧ p v=u) := by
  let vs := (List.finRange k).erase root
  have mem (x : Fin k) : x ∈ vs ↔ x≠root := by
    by_cases h : x=root
    · subst x; simp [vs,(List.nodup_finRange k).not_mem_erase]
    · simp [vs,List.mem_erase_of_ne h,h,List.mem_finRange]
  let keys := vs.map (fun x => edgeKey x (p x))
  have nodup : keys.Nodup := List.pairwise_map.mpr (((List.nodup_finRange k).erase root).imp_of_mem
    (fun a b ne eq => by
      rcases sameKey eq with h|h
      · exact ne h.1
      · have ha := (parent _ ((mem _).mp a)).2
        have hb := (parent _ ((mem _).mp b)).2
        rw [h.2] at ha; rw [← h.1] at hb; omega))
  have sub : keys ⊆ Catalog.edges t := by
    intro z hz; obtain ⟨x,h,rfl⟩ := List.mem_map.mp hz
    exact memberKey (parent x ((mem x).mp h)).1
  have len : (Catalog.edges t).length = t.edgeCount := by
    simp only [Catalog.edges,Catalog.rows,List.length_flatMap,List.length_map,List.sum_eq_foldl_nat,
      List.foldl_map,FinGraph.edgeCount]
  have all := Catalog.cover nodup sub (by simp [keys,vs,List.mem_finRange,len]; have := tree.2; omega)
  obtain ⟨x,hx,h⟩ := List.mem_map.mp (all (memberKey e))
  rcases sameKey h with h₁|h₂
  · exact Or.inl (h₁.1 ▸ And.intro ((mem _).mp hx) h₁.2)
  · exact Or.inr (h₂.1 ▸ And.intro ((mem _).mp hx) h₂.2)

private theorem unroll {k} {t : FinGraph k} {u v} {d}
    (h : t.DistAtMost (d+1) u v) :
    u=v ∨ ∃ w, t.adj u w = true ∧ t.DistAtMost d w v := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rcases h with h|h
    · rcases ih h with e|⟨w,e,r⟩
      · exact Or.inl e
      · exact Or.inr ⟨w,e,Or.inl r⟩
    · exact Or.inr h

private theorem leafNeighbor {k} {t : FinGraph k} {u : Fin k} (leaf : t.degree u=1) :
    ∃ v, t.adj u v = true ∧ ∀ w, t.adj u w = true → w=v := by
  obtain ⟨v,h⟩ := List.length_eq_one_iff.mp leaf
  have mem (w) (e : t.adj u w=true) : w=v := by
    have a : w ∈ (List.finRange k).filter (t.adj u) := List.mem_filter.mpr ⟨List.mem_finRange w,e⟩
    simpa [h] using a
  have a : v ∈ (List.finRange k).filter (t.adj u) := by simp [h]
  exact ⟨v,(List.mem_filter.mp a).2,mem⟩

theorem step {k} {t : FinGraph k} (tree : t.IsTree) (diam : t.DiamAtMost 3) : Nonempty (Step t) := by
  classical
  by_cases tiny : k ≤ 1
  · have pos := tree.2
    apply starStep
    exact ⟨⟨0,by omega⟩,fun u v _ => Or.inl (Fin.ext (by omega))⟩
  obtain ⟨a,la⟩ := Paths.existsLeaf tree (by omega)
  obtain ⟨c,ac,onlyC⟩ := leafNeighbor la
  have reflNe u v (e : t.adj u v=true) : u≠v := by rintro rfl; simp [t.loopless] at e
  have within (v) : t.DistAtMost 2 c v := by
    rcases unroll (diam a v) with h|⟨w,e,h⟩
    · subst v; exact Or.inl (Or.inr ⟨a,by rwa [t.symm],rfl⟩)
    · rwa [onlyC w e] at h
  let deep (v : Fin k) := v≠c ∧ t.adj c v=false
  have mid v (h : deep v) : ∃ x, t.adj c x=true ∧ t.adj x v=true := by
    obtain ⟨ne,far⟩ := h
    rcases unroll (within v) with eq|⟨x,e,h⟩
    · exact False.elim (ne eq.symm)
    rcases unroll h with eq|⟨w,ex,hw⟩
    · simp [eq,far] at e
    · change w=v at hw; exact ⟨x,e,hw ▸ ex⟩
  let p (v : Fin k) := if h : deep v then (mid v h).choose else c
  let depth (v : Fin k) : Nat := if v=c then 0 else if deep v then 2 else 1
  have de v (h : deep v) : t.adj c (p v)=true ∧ t.adj (p v) v=true := by
    simpa [p,h] using (mid v h).choose_spec
  have parent v (ne : v≠c) : t.adj v (p v)=true ∧ depth (p v)<depth v := by
    by_cases h : deep v
    · obtain ⟨e,s⟩ := de v h
      have nc := Ne.symm (reflNe _ _ e)
      have shallow : ¬deep (p v) := by simp [deep,e]
      exact ⟨by rwa [t.symm], by simp [depth,ne,h,nc,shallow]⟩
    · have e : t.adj c v=true := by cases he : t.adj c v <;> simp_all [deep]
      exact ⟨by simpa [p,h,t.symm v c] using e,by simp [depth,p,h,ne]⟩
  have onlyParent v (dv : deep v) w (e : t.adj v w=true) : p v=w := by
    rcases allParent tree c depth p parent e with h|h
    · exact h.2
    · have drop := (parent w h.1).2
      rw [h.2] at drop
      have ne := dv.1
      simp only [depth,ne,ite_false,dv,ite_true] at drop
      split at drop <;> (first | omega | split at drop <;> omega)
  by_cases existsDeep : ∃ x, deep x
  · obtain ⟨z,dz⟩ := existsDeep
    let d := p z
    have cd : t.adj c d = true := (de z dz).1
    have nd := reflNe c d cd
    have allDeep u (du : deep u) : p u = d := by
      rcases unroll (diam u z) with eq|⟨v,e,h⟩
      · exact congrArg p eq
      rw [← onlyParent u du v e] at h
      have pc := (de u du).1
      have pne : p u≠z := by intro he; rw [he,dz.2] at pc; contradiction
      rcases unroll h with eq|⟨w,ew,h⟩
      · contradiction
      rcases unroll h with eq|⟨y,ey,hy⟩
      · rw [eq] at ew
        exact (onlyParent z dz (p u) (by rwa [t.symm])).symm
      · change y=z at hy; subst y
        have wd : d=w := onlyParent z dz w (by rwa [t.symm])
        have sameDepth : depth (p u) = depth w := by
          have dc := Ne.symm nd
          have uc := Ne.symm (reflNe c (p u) pc)
          rw [← wd]; simp [depth,uc,dc,deep,pc,cd]
        rcases allParent tree c depth p parent ew with f|f
        · have dec := (parent _ f.1).2; rw [f.2,sameDepth] at dec; omega
        · have dec := (parent _ f.1).2; rw [f.2,sameDepth] at dec; omega
    apply DoubleStars.stepOfCentres c d nd (fun v => t.adj c v)
    have classify v (ne : v≠c) :
        (p v=c ∧ (v=d ∨ v≠c ∧ v≠d ∧ t.adj c v=true)) ∨
        (p v=d ∧ v≠c ∧ v≠d ∧ t.adj c v=false) := by
      by_cases h : deep v
      · exact Or.inr ⟨allDeep v h,ne,fun eq => by have := h.2; rw [eq,cd] at this; contradiction,h.2⟩
      · have e : t.adj c v=true := by cases he : t.adj c v <;> simp_all [deep]
        exact Or.inl ⟨by simp [p,h],by by_cases eq : v=d <;> simp [eq,ne,e]⟩
    intro u v e
    rcases allParent tree c depth p parent e with f|f
    · rcases classify u f.1 with ⟨hc,s⟩|⟨hd,s⟩
      · exact Or.inr (Or.inr (Or.inl ⟨f.2.symm.trans hc,s⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨f.2.symm.trans hd,Or.inr s⟩))
    · rcases classify v f.1 with ⟨hc,s⟩|⟨hd,s⟩
      · exact Or.inl ⟨f.2.symm.trans hc,s⟩
      · exact Or.inr (Or.inl ⟨f.2.symm.trans hd,Or.inr s⟩)
  · apply starStep
    refine ⟨c,fun u v e => ?_⟩
    rcases allParent tree c depth p parent e with f|f
    · exact Or.inr (f.2.symm.trans (by simp [p,show ¬deep u from fun h => existsDeep ⟨_,h⟩]))
    · exact Or.inl (f.2.symm.trans (by simp [p,show ¬deep v from fun h => existsDeep ⟨_,h⟩]))

end TreePacking.DiameterThree
