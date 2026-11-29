import ErdosGyarfas.Diameter4Certificates
import ErdosGyarfas.BipartiteDiameter
import ErdosGyarfas.ShortCycles
import ErdosGyarfas.Path12

namespace ErdosGyarfas.Solution

theorem diam4_short_cycle {n} (positive : 0 < n) (G : FinGraph n)
    (md : G.MinDegAtLeast 2) (diam : G.HasDiamAtMost4) :
    ∃ L, L ≤ 9 ∧ G.HasCycleOfLen L :=
  Diameter4.shortCycle positive G md diam

theorem diam4_girth_ge_7 {n} (positive : 0 < n) (G : FinGraph n)
    (md : G.MinDegAtLeast 3) (diam : G.HasDiamAtMost4)
    (girth : ∀ L, L < 7 → ¬G.HasCycleOfLen L) : G.HasPow2Cycle := by
  by_cases seven : G.HasCycleOfLen 7
  · obtain ⟨L,h | h,c⟩ := Diameter4.fromCycle7 G md diam seven
    · exact False.elim (girth L h c)
    · exact ⟨L,h,c⟩
  by_cases eight : G.HasCycleOfLen 8
  · exact ⟨8,⟨3,by decide,rfl⟩,eight⟩
  have lower {L} (c : G.HasCycleOfLen L) : 9 ≤ L := by
    have lo : 7 ≤ L := Nat.le_of_not_gt (fun h => girth _ h c)
    have h7 : L ≠ 7 := fun eq => seven (eq ▸ c)
    have h8 : L ≠ 8 := fun eq => eight (eq ▸ c)
    omega
  obtain ⟨L,le,c⟩ := diam4_short_cycle positive G (fun v => Nat.le_trans (by decide) (md v)) diam
  obtain rfl : L = 9 := Nat.le_antisymm le (lower c)
  obtain ⟨j,h | h,c'⟩ := Diameter4.fromCycle9 G md diam c
  · exact False.elim (Nat.not_lt_of_ge (lower c') h)
  · exact ⟨j,h,c'⟩

private theorem bipartite_even {n L} {G : FinGraph n} (bi : BipartiteDiameter.Bipartite G)
    (cyc : G.HasCycleOfLen L) : L % 2 = 0 := by
  obtain ⟨col,paint⟩ := bi
  obtain ⟨lo,p,_,edge⟩ := cyc
  let color (i : Nat) := col (p ⟨i % L, Nat.mod_lt _ (by omega)⟩)
  have toggle (i : Nat) : color (i+1) = !(color i) := by
    have diff := paint _ _ (edge ⟨i%L,Nat.mod_lt _ (by omega)⟩)
    change color i ≠ col (p ⟨(i%L+1)%L,_⟩) at diff
    simp only [Nat.mod_add_mod] at diff
    change color i ≠ color (i+1) at diff
    cases e : color i <;> cases h : color (i+1) <;> simp_all
  have parity (i : Nat) : color i = (if i % 2 = 0 then color 0 else !(color 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [toggle,ih]
      split <;> split <;> simp_all <;> omega
  apply Classical.byContradiction
  intro odd
  have diff := parity L
  simp only [ite_eq_right odd] at diff
  have same : color L = color 0 := by simp [color]
  rw [same] at diff
  cases eq : color 0 <;> simp [eq] at diff

theorem bipartite_diam4 {n} (positive : 0 < n) (G : FinGraph n)
    (bi : BipartiteDiameter.Bipartite G) (diam : G.HasDiamAtMost4)
    (md : G.MinDegAtLeast 3) : G.HasPow2Cycle := by
  by_cases four : G.HasCycleOfLen 4
  · exact ⟨4,⟨2,by decide,rfl⟩,four⟩
  by_cases six : G.HasCycleOfLen 6
  · obtain ⟨L,odd | h,c⟩ := Diameter4.fromSixOddOrPow G md diam six
    · change L % 2 = 1 at odd
      have := bipartite_even bi c
      omega
    · exact ⟨L,h,c⟩
  apply diam4_girth_ge_7 positive G md diam
  intro L lt c
  have := c.1
  have even := bipartite_even bi c
  have h4 : L ≠ 4 := fun h => four (h ▸ c)
  have h6 : L ≠ 6 := fun h => six (h ▸ c)
  omega

theorem claw_free_diam4 {n} (positive : 0 < n) (G : FinGraph n)
    (cf : G.IsClawFree) (diam : G.HasDiamAtMost4) (md : G.MinDegAtLeast 3) : G.HasPow2Cycle := by
  by_cases path : G.HasInducedPath 12
  · obtain ⟨L,h | h,c⟩ := Diameter4.fromPath12 G md diam path
    · obtain ⟨lo,hi⟩ : 4 ≤ L ∧ L ≤ 8 := h
      rcases ShortCycles.shortCycle lo hi c md cf with four | eight
      · exact ⟨4,⟨2,by decide,rfl⟩,four⟩
      · exact ⟨8,⟨3,by decide,rfl⟩,eight⟩
    · exact ⟨L,h,c⟩
  · exact PathCertificates.free12 positive G md path

end ErdosGyarfas.Solution
