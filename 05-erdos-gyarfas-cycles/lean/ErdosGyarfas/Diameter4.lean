import ErdosGyarfas.PathGirth

namespace ErdosGyarfas
open Local PathGirth

/-- A walk with exactly the specified number of edges. -/
inductive WalkOfLength {n} (G : FinGraph n) : Nat → Fin n → Fin n → Prop
  | nil (v) : WalkOfLength G 0 v v
  | cons {d a b c} : Edge G a b → WalkOfLength G d b c → WalkOfLength G (d+1) a c

def FinGraph.HasDiamAtMost4 {n} (G : FinGraph n) : Prop :=
  ∀ a b, ∃ d, d ≤ 4 ∧ WalkOfLength G d a b

namespace Diameter4

private def tail {n l} {G : FinGraph n} (p : Chain G (l+2)) : Chain G (l+1) where
  vertex i := p.vertex i.succ
  inj _ _ eq := Fin.ext (Nat.succ.inj (congrArg Fin.val (p.inj _ _ eq)))
  edge _ _ eq := p.edge _ _ (by simp; omega)

private def prepend {n l} {G : FinGraph n} (p : Chain G (l+1)) {w}
    (fresh : ∀ i, w ≠ p.vertex i) (adj : Edge G w (p.vertex 0)) : Chain G (l+2) where
  vertex := Fin.cases w p.vertex
  inj i j := by
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro h; exact False.elim (fresh b h)
    · intro h; exact False.elim (fresh a h.symm)
    · intro h; exact congrArg Fin.succ (p.inj a b h)
  edge i j := by
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro h
      have eq : b = 0 := Fin.ext (by simpa using h.symm)
      subst b
      exact adj
    · simp
    · intro h; exact p.edge a b (by simpa using h)

-- Follow the shortcut back toward the far end of the chain. Each step either
-- retraces one edge, adds a fresh vertex, or closes a short simple cycle.
theorem shortcut {n d limit} {G : FinGraph n} {a b} (walk : WalkOfLength G d a b)
    (noCycle : ∀ L, L ≤ limit → ¬G.HasCycleOfLen L) :
    ∀ l (p : Chain G (l+2)), d ≤ l → l+d+1 ≤ limit →
      a = p.vertex 0 → b = p.vertex (Fin.last (l+1)) → False := by
  induction walk with
  | nil =>
    intro l p _ _ h₀ h₁
    have eq := congrArg Fin.val (p.inj _ _ (h₀.symm.trans h₁))
    simp at eq
  | @cons d a w b edge _ ih =>
    intro l p lo hi ha hb
    subst a
    cases l with
    | zero => omega
    | succ l =>
      by_cases hit : ∃ i, w = p.vertex i
      · obtain ⟨i,rfl⟩ := hit
        by_cases prev : i.val = 1
        · apply ih l (tail p) (by omega) (by omega) _ hb
          exact congrArg p.vertex (Fin.ext prev)
        have nz : i.val ≠ 0 := by
          intro eq
          exact distinct edge (congrArg p.vertex (Fin.ext eq.symm))
        exact noCycle _ (by have := i.isLt; simp; omega)
          (chordCycle p 0 i (by simp; omega) (reverse edge))
      · apply ih _ (prepend p (fun i eq => hit ⟨i,eq⟩) (reverse edge)) (by omega) (by omega) rfl
        exact hb

theorem shortCycle {n} (positive : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 2)
    (diam : G.HasDiamAtMost4) : ∃ L, L ≤ 9 ∧ G.HasCycleOfLen L := by
  apply Classical.byContradiction
  intro no
  have path : G.HasInducedPath 6 := by
    apply Classical.byContradiction
    intro free
    obtain ⟨L,small,cycle⟩ := PathGirth.shortCycle positive G md free
    exact no ⟨L,by omega,cycle⟩
  obtain ⟨f,inj,adj⟩ := path
  let p : Chain G 6 := ⟨f,inj,fun i j eq => (adj i j).2 (Or.inl eq)⟩
  obtain ⟨d,le,walk⟩ := diam (p.vertex 0) (p.vertex (Fin.last 5))
  exact shortcut (limit := 9) walk (fun L h c => no ⟨L,h,c⟩) 4 p le (by omega) rfl rfl

theorem shortCycleWithoutFourEight {n} (positive : 0 < n) (G : FinGraph n)
    (md : G.MinDegAtLeast 2) (diam : G.HasDiamAtMost4)
    (noFour : ¬G.HasCycleOfLen 4) (noEight : ¬G.HasCycleOfLen 8) :
    ∃ L, (L = 3 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 9) ∧ G.HasCycleOfLen L := by
  obtain ⟨L, upper, cycle⟩ := shortCycle positive G md diam
  have lower := cycle.1
  have h4 : L ≠ 4 := fun eq => noFour (eq ▸ cycle)
  have h8 : L ≠ 8 := fun eq => noEight (eq ▸ cycle)
  exact ⟨L, by omega, cycle⟩

end Diameter4
end ErdosGyarfas
