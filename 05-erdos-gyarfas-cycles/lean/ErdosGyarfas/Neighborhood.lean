import ErdosGyarfas.Claw

namespace ErdosGyarfas.Neighborhood

open Local
variable {n : Nat} {G : FinGraph n}

private theorem exhaust {v : Fin n} {xs : List (Fin n)}
    (simple : xs.Nodup) (size : xs.length = G.deg v) (adj : ∀ u ∈ xs, Edge G v u)
    {w : Fin n} (vw : Edge G v w) : w ∈ xs := by
  apply Classical.byContradiction
  intro miss
  have nd := List.nodup_cons.mpr (And.intro miss simple)
  have sub : w::xs ⊆ (List.finRange n).filter (G.adj v) := by
    intro u hu
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, ?_⟩
    rcases List.mem_cons.mp hu with rfl | h
    · exact vw
    · exact adj u h
  have bound := nd.length_le_of_subset sub
  change xs.length+1 ≤ G.deg v at bound
  omega

/-- An unordered triangle on the three indicated vertices. -/
def Triangle (G : FinGraph n) (x a b : Fin n) := Edge G x a ∧ Edge G x b ∧ Edge G a b

private theorem chooseTriangle {v : Fin n} (cf : G.IsClawFree) (deg : 3 ≤ G.deg v) :
    ∃ a b c, Triangle G v a b ∧ Edge G v c ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨x, vx, _⟩ := neighborOutside (G := G) v [] (Nat.lt_of_lt_of_le (by simp) deg)
  obtain ⟨y, vy, hy⟩ := neighborOutside (G := G) v [x] (Nat.lt_of_lt_of_le (by simp) deg)
  obtain ⟨z, vz, hz⟩ := neighborOutside (G := G) v [x,y] (Nat.lt_of_lt_of_le (by simp) deg)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy hz
  rcases Claw.triple cf vx vy vz (Ne.symm hy) (Ne.symm hz.1) (Ne.symm hz.2) with xy | xz | yz
  · exact ⟨x,y,z,⟨vx,vy,xy⟩,vz,Ne.symm hz.1,Ne.symm hz.2⟩
  · exact ⟨x,z,y,⟨vx,vz,xz⟩,vy,Ne.symm hy,hz.2⟩
  · exact ⟨y,z,x,⟨vy,vz,yz⟩,vx,hy,hz.1⟩

theorem degreeThree {v : Fin n} (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4)
    (deg : G.deg v = 3) : ∃ a b c, Triangle G v a b ∧ Edge G v c ∧
    a ≠ c ∧ b ≠ c ∧ ¬Edge G a c ∧ ¬Edge G b c ∧
    ∀ w, Edge G v w ↔ w = a ∨ w = b ∨ w = c := by
  obtain ⟨a,b,c,⟨va,vb,ab⟩,vc,ac,bc⟩ := chooseTriangle cf (by omega : 3 ≤ G.deg v)
  refine ⟨a,b,c,⟨va,vb,ab⟩,vc,ac,bc,?_,?_,?_⟩
  · exact fun h => bc (Claw.mateUnique hc va vb vc ab h)
  · exact fun h => ac (Claw.mateUnique hc vb va vc (reverse ab) h)
  intro w
  constructor
  · intro vw
    have adj : ∀ u ∈ [a,b,c], Edge G v u := by
      intro u hu
      simp at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have simple : [a,b,c].Nodup := by simp [List.nodup_cons, distinct ab, ac, bc]
    simpa using exhaust simple (by simp [deg]) adj vw
  · rintro (rfl | rfl | rfl) <;> assumption

theorem degreeFour {v : Fin n} (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4)
    (deg : G.deg v = 4) : ∃ a b c d, Triangle G v a b ∧ Triangle G v c d ∧
    [a,b,c,d].Nodup ∧ ¬Edge G a c ∧ ¬Edge G a d ∧ ¬Edge G b c ∧ ¬Edge G b d ∧
    ∀ w, Edge G v w ↔ w = a ∨ w = b ∨ w = c ∨ w = d := by
  obtain ⟨a,b,c,⟨va,vb,ab⟩,vc,ac,bc⟩ := chooseTriangle cf (by omega : 3 ≤ G.deg v)
  obtain ⟨d, vd, hd⟩ := neighborOutside (G := G) v [a,b,c] (by simp [deg])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  have ad := Ne.symm hd.1
  have bd := Ne.symm hd.2.1
  have cd := Ne.symm hd.2.2
  have away {x y t} (vx : Edge G v x) (vy : Edge G v y) (vt : Edge G v t)
      (xy : Edge G x y) (yt : y ≠ t) : ¬Edge G x t := fun xt => yt (Claw.mateUnique hc vx vy vt xy xt)
  have nac := away va vb vc ab bc
  have nad := away va vb vd ab bd
  have nbc := away vb va vc (reverse ab) ac
  have nbd := away vb va vd (reverse ab) ad
  have ecd := ((Claw.triple cf va vc vd ac ad cd).resolve_left nac).resolve_left nad
  have simple : [a,b,c,d].Nodup := by simp [List.nodup_cons, distinct ab, ac, ad, bc, bd, cd]
  refine ⟨a,b,c,d,⟨va,vb,ab⟩,⟨vc,vd,ecd⟩,simple,nac,nad,nbc,nbd,?_⟩
  intro w
  constructor
  · intro vw
    have adj : ∀ u ∈ [a,b,c,d], Edge G v u := by
      intro u hu
      simp at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    simpa using exhaust simple (by simp [deg]) adj vw
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

end ErdosGyarfas.Neighborhood
