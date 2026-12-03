import KotzigP1F.Targets
import KotzigP1F.PrimeGA
import KotzigP1F.Multiplier

namespace KotzigP1F.Solution

/-- Trivial base case `K_2` (`n = 1`). -/
theorem p1f_k2 : HasP1F 1 := by
  refine ⟨{
    mate := fun _ x => ⟨1 - x.val, by omega⟩
    invol := by intro _ x; apply Fin.ext; dsimp; omega
    no_fix := by intro _ x h; have hv := congrArg Fin.val h; dsimp at hv; omega
    disjoint := by intro c₁ c₂ _ _; apply Fin.ext; omega
    cover := by
      intro x y hne
      refine ⟨⟨0, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp
      have : x.val ≠ y.val := fun h => hne (Fin.ext h)
      omega
  }, ?_⟩
  intro c₁ c₂ hne
  exact absurd (Fin.ext (by omega)) hne


/-- Develop a base row on the cyclic group, fixing the last vertex. -/
def cyclicTable (n : Nat) (base : Array Nat) : MateTable n := fun c x =>
  let q := 2*n-1
  let y := if x.val = q then q else (x.val+q-c.val)%q
  let z := base[y]?.getD q
  let out := if z = q then q else (z+c.val)%q
  ⟨out % (2*n), Nat.mod_lt _ (by have := x.isLt; omega)⟩

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem p1f_k4 : Target_P1F_K4 :=
  verifyP1F_sound (table := cyclicTable 2 #[3, 2, 1, 0]) (by decide +kernel)

theorem p1f_k6 : Target_P1F_K6 :=
  verifyP1F_sound (table := cyclicTable 3 #[5, 4, 3, 2, 1, 0]) (by decide +kernel)

theorem p1f_k8 : Target_P1F_K8 :=
  verifyP1F_sound (table := cyclicTable 4 #[7, 6, 5, 4, 3, 2, 1, 0]) (by decide +kernel)

theorem p1f_k16 : Target_P1F_K16 :=
  verifyP1F_sound (table := cyclicTable 8 #[15, 10, 12, 4, 3, 7, 14, 5, 11, 13, 1, 8, 2, 9, 6, 0]) (by decide +kernel)

end KotzigP1F.Solution
