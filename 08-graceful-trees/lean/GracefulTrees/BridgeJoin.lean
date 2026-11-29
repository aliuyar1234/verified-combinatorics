import GracefulTrees.BoundedSpiders
import GracefulTrees.FourLeaf

namespace GracefulTrees

def swapRoot (P : RootedPattern) (v : Fin (P.size+1)) :=
  if v = P.root then 0 else if v = 0 then P.root else v

theorem swapTwice (P : RootedPattern) (v : Fin (P.size+1)) :
    swapRoot P (swapRoot P v) = v := by
  by_cases h : v = P.root
  · subst v
    by_cases hz : P.root = 0 <;> simp [swapRoot, hz]
  · by_cases hz : v = 0 <;> simp [swapRoot, h, hz] <;> grind

/-- Change vertex numbers so the chosen root is vertex number zero. -/
abbrev RootedPattern.zeroFirst (P : RootedPattern) : RootedPattern where
  size := P.size
  root := 0
  edge := fun i => (swapRoot P (P.edge i).1, swapRoot P (P.edge i).2)

def RootedLabeling.zeroFirst {P : RootedPattern} (F : RootedLabeling P) :
    RootedLabeling P.zeroFirst where
  label := fun v => F.label (swapRoot P v)
  zero := by
    by_cases h : 0 = P.root
    · simpa [RootedPattern.zeroFirst, swapRoot, ← h] using F.zero
    · simpa [RootedPattern.zeroFirst, swapRoot, h] using F.zero
  inj := fun a b h => by
    have same := congrArg (swapRoot P) (F.inj _ _ h)
    simpa only [swapTwice] using same
  positive := fun i => by simpa only [RootedPattern.zeroFirst, edgeWeight, swapTwice] using F.positive i
  distinct := fun i j h => F.distinct i j (by simpa only [RootedPattern.zeroFirst, edgeWeight, swapTwice] using h)

/-- Extend any prescribed-zero core by a bridge of arbitrary length, then join
an alpha path at its new tip. The two exterior arm lengths may each be up to 20. -/
theorem graceful_bridge_path_join {n : Nat} {T : FinTree n} {P : RootedPattern}
    (G : RootedLabeling P) (m : Nat) (d e : Fin 21) (hp : d.val ≠ 2 ∨ e.val ≠ 2)
    (hT : RealizesPattern T ((junctionPath d e).joinAt (P.addPath m).zeroFirst
      (junctionPath d e).root)) : IsGraceful T := by
  obtain ⟨F, cut, cross⟩ := bounded_junction_alpha d e hp
  exact graceful_zero_alpha_join F (G.addPath m).zeroFirst cut cross rfl hT

/-- Degree-4/degree-3 family with unrestricted bridge length and bounded exterior arms. -/
theorem graceful_bounded_double_hub {n : Nat} {T : FinTree n} (a b c : Fin 20)
    (hab : a ≤ b) (hbc : b ≤ c) (m : Nat) (d e : Fin 21) (hp : d.val ≠ 2 ∨ e.val ≠ 2)
    (hT : RealizesPattern T ((junctionPath d e).joinAt
      (((threeArmSpider (a.val+1) (b.val+1) (c.val+1)).addPath m).zeroFirst)
      (junctionPath d e).root)) : IsGraceful T :=
  graceful_bridge_path_join (bounded_three_arm_hub_zero a b c hab hbc) m d e hp hT

/-- The symmetric triple-hub family with both exterior pairs (1,1), both
bridges of length 1, and any middle arm. This includes the case in which
the proposed internal-zero reduction fails from either end. -/
theorem graceful_unit_ends_middle_arm {n : Nat} {T : FinTree n} (k : Nat)
    (hT : RealizesPattern T (((FourLeafCore.mk 2 0 0 0 0).pattern 1).addPath k)) :
    IsGraceful T := graceful_four_leaf_core_extension _ (by decide) (by decide) (by decide)
      (by decide) (by decide) 1 (by decide) k hT

end GracefulTrees
