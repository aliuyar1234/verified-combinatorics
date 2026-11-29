import AharoniBerger.ReindexMin
import AharoniBerger.ShapeEnum

namespace AharoniBerger.Shape5

/-- The five base-five digits give the images of the colors. -/
def colorMap (code : Nat) (c : Fin 5) : Fin 5 :=
  ⟨(code / 5^c.val) % 5, Nat.mod_lt _ (by decide)⟩

private def bijective (code : Nat) : Bool :=
  decide (∀ a b : Fin 5, colorMap code a = colorMap code b → a = b)

def permutations : List Nat := (List.range (5^5)).filter bijective

/-- Every permutation has a code in the finite search. -/
theorem permutation_complete (p : Fin 5 → Fin 5) (hp : Function.Injective p) :
    ∃ code ∈ permutations, colorMap code = p := by
  let code := (p 0).val + 5*(p 1).val + 25*(p 2).val + 125*(p 3).val + 625*(p 4).val
  have himage : colorMap code = p := by
    funext c
    have hc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
    rcases hc with h|h|h|h|h <;> subst c <;> apply Fin.ext
    all_goals unfold colorMap
    · change code / 1 % 5 = (p 0).val; dsimp [code]; omega
    · change code / 5 % 5 = (p 1).val; dsimp [code]; omega
    · change code / 25 % 5 = (p 2).val; dsimp [code]; omega
    · change code / 125 % 5 = (p 3).val; dsimp [code]; omega
    · change code / 625 % 5 = (p 4).val; dsimp [code]; omega
  refine ⟨code, List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩, himage⟩
  · dsimp [code]; omega
  · simp only [bijective,himage,decide_eq_true_eq]
    exact fun _ _ h => hp h

/-- Saturated supports attaining maximum incidence score under color permutations. -/
def canonicalPatterns (m : Nat) : List (List Nat) :=
  (Left.supportPatterns 5 m).filter fun s =>
    permutations.all fun code => score (s.map (rename (colorMap code))) ≤ score s

theorem mem_canonicalPatterns_iff {m : Nat} {s : List Nat} :
    s ∈ canonicalPatterns m ↔ s ∈ Left.supportPatterns 5 m ∧
      ∀ p : Fin 5 → Fin 5, Function.Injective p → score (s.map (rename p)) ≤ score s := by
  constructor
  · intro h
    obtain ⟨hs,hm⟩ := List.mem_filter.mp h
    refine ⟨hs, fun p hp => ?_⟩
    obtain ⟨code,hcode,rfl⟩ := permutation_complete p hp
    exact of_decide_eq_true (List.all_eq_true.mp hm code hcode)
  · rintro ⟨hs,hm⟩
    refine List.mem_filter.mpr ⟨hs, List.all_eq_true.mpr ?_⟩
    intro code hcode
    apply decide_eq_true
    apply hm
    have hb : bijective code = true := (List.mem_filter.mp hcode).2
    simp only [bijective, decide_eq_true_eq] at hb
    intro a b he
    exact hb a b he

theorem of_canonicalPatterns (hm : 0 < m)
    (allGood : ∀ s ∈ canonicalPatterns m, Left.ShapeGood 5 m s) : AharoniBergerAt 5 m := by
  apply of_max_shape_good hm
  intro s hs hb hi hc hmax
  exact allGood s (mem_canonicalPatterns_iff.mpr ⟨Left.mem_supportPatterns hs hb hi hc,hmax⟩)

end AharoniBerger.Shape5
