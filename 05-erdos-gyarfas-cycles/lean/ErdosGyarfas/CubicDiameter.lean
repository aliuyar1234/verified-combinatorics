import ErdosGyarfas.Cubic

namespace ErdosGyarfas.CubicDiameter

open Local Neighborhood Cubic Lifting
variable {n : Nat} {G : FinGraph n}

private def Linked (C : Contraction G) (a b : Fin n) :=
  ∃ p, Together G a p ∧ Together G (C.mate p) b

private def Hop (C : Contraction G) (a b : Fin n) := Together G a b ∨ C.mate a = b

private theorem hop (C : Contraction G) {a b : Fin n} (h : Edge G a b) : Hop C a b := by
  classical
  exact if t : Together G a b then Or.inl t else Or.inr ((C.mates a b).mpr ⟨h,t⟩)

private theorem threeHops (C : Contraction G) (diam : G.HasDiamAtMost3) (a b : Fin n) :
    ∃ x y, Hop C a x ∧ Hop C x y ∧ Hop C y b := by
  have stay (v) : Hop C v v := Or.inl (Or.inl rfl)
  rcases diam a b with rfl | ab | ⟨x,ax,xb⟩ | ⟨x,y,ax,xy,yb⟩
  · exact ⟨a,a,stay _,stay _,stay _⟩
  · exact ⟨a,a,stay _,stay _,hop C ab⟩
  · exact ⟨a,x,stay _,hop C ax,hop C xb⟩
  · exact ⟨x,y,hop C ax,hop C xy,hop C yb⟩

private theorem distance (C : Contraction G) (diam : G.HasDiamAtMost3) (a b : Fin n) :
    Together G a b ∨ Linked C a b ∨ Together G (C.mate a) (C.mate b) := by
  obtain ⟨x,y,ax,xy,yb⟩ := threeHops C diam a b
  rcases ax with ax | rfl <;> rcases xy with xy | rfl <;> rcases yb with yb | rfl
  · exact Or.inl (C.trans ax (C.trans xy yb))
  · exact Or.inr (Or.inl ⟨_,C.trans ax xy,Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨_,ax,yb⟩)
  · simpa only [C.involution] using Or.inl ax
  · exact Or.inr (Or.inl ⟨_,Or.inl rfl,C.trans xy yb⟩)
  · exact Or.inr (Or.inr (by simpa only [C.involution] using xy))
  · exact Or.inl (by simpa only [C.involution] using yb)
  · exact Or.inr (Or.inl ⟨a,Or.inl rfl,Or.inl (by simp [C.involution])⟩)

private theorem complete (C : Contraction G) (diam : G.HasDiamAtMost3) {a b : Fin n}
    (far : ¬Together G a b) : Linked C a b := by
  apply Classical.byContradiction
  intro none
  obtain ⟨p,q,tri,all⟩ := C.fiber a
  have ap : Together G a p := (all p).mpr (by simp)
  have ma := ((distance C diam a b).resolve_left far).resolve_left none
  have pb : ¬Together G p b := fun h => far (C.trans ap h)
  have noPB : ¬Linked C p b := by
    rintro ⟨w,pw,wb⟩
    exact none ⟨w,C.trans ap pw,wb⟩
  have mp := ((distance C diam p b).resolve_left pb).resolve_left noPB
  exact distinct tri.1 (C.simple ap (C.trans ma (symmetric mp)))

/-- For diameter at most three every two distinct core vertices are joined
by an edge, expressed by its two incident ports. -/
theorem contractedComplete (C : Contraction G) (diam : G.HasDiamAtMost3) {a b : Fin n}
    (apart : ¬Together G a b) : ∃ p, Together G a p ∧ Together G (C.mate p) b :=
  complete C diam apart

end ErdosGyarfas.CubicDiameter
