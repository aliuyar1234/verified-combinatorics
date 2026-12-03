import GallaiPath.Defs
import GallaiPath.Targets
import GallaiPath.TriangleFamily
import GallaiPath.Peeling
import GallaiPath.Capacity
import GallaiPath.Hamilton

namespace GallaiPath.Solution

/-- Starter sanity theorem: every simple graph on `n ≤ 2` vertices decomposes into at most `⌈n/2⌉` paths. -/
theorem gallai_le_2 {n : Nat} (hn : n ≤ 2) (G : FinGraph n) :
    G.HasPathDecomp ((n + 1) / 2) := by
  by_cases h0 : n = 0
  · subst h0
    refine ⟨0, fun i => Fin.elim0 i, by omega, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    intro u
    exact Fin.elim0 u
  by_cases h1 : n = 1
  · subst h1
    refine ⟨0, fun i => Fin.elim0 i, by omega, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    intro u v huv
    have heq : u = v := Fin.ext (by omega)
    subst heq
    rw [G.loopless] at huv
    cases huv
  have h2 : n = 2 := by omega
  subst h2
  by_cases hedge : G.adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true
  · refine ⟨1, fun _ => [⟨0, by decide⟩, ⟨1, by decide⟩], by decide, ?_, ?_, ?_⟩
    · intro _
      refine ⟨?_, hedge, trivial⟩
      dsimp
      decide
    · intro u v huv
      refine ⟨⟨0, by decide⟩, ?_⟩
      have hu := u.isLt
      have hv := v.isLt
      have hne : u.val ≠ v.val := by
        intro h
        have heq : u = v := Fin.ext h
        subst heq
        rw [G.loopless] at huv
        cases huv
      by_cases hu0 : u.val = 0
      · have hv1 : v.val = 1 := by omega
        exact Or.inl (Or.inl ⟨Fin.ext hu0.symm, Fin.ext hv1.symm⟩)
      · have hu1 : u.val = 1 := by omega
        have hv0 : v.val = 0 := by omega
        exact Or.inl (Or.inr ⟨Fin.ext hv0.symm, Fin.ext hu1.symm⟩)
    · intro i j _ _ _ _
      exact Subsingleton.elim i j
  · refine ⟨0, fun i => Fin.elim0 i, by decide, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    intro u v huv
    have hu := u.isLt
    have hv := v.isLt
    have hne : u.val ≠ v.val := by
      intro h
      have heq : u = v := Fin.ext h
      subst heq
      rw [G.loopless] at huv
      cases huv
    by_cases hu0 : u.val = 0
    · have hv1 : v.val = 1 := by omega
      have h01 : G.adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
        have eu : u = ⟨0, by decide⟩ := Fin.ext hu0
        have ev : v = ⟨1, by decide⟩ := Fin.ext hv1
        rwa [eu, ev] at huv
      exact False.elim (hedge h01)
    · have hu1 : u.val = 1 := by omega
      have hv0 : v.val = 0 := by omega
      have h10 : G.adj ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by
        have eu : u = ⟨1, by decide⟩ := Fin.ext hu1
        have ev : v = ⟨0, by decide⟩ := Fin.ext hv0
        rwa [eu, ev] at huv
      rw [G.symm] at h10
      exact False.elim (hedge h10)

end GallaiPath.Solution
