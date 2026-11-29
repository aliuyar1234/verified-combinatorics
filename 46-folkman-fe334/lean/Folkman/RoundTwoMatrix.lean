import Folkman.RoundTwoQuadratic
import Folkman.PairBounds

namespace Folkman.Solution.RoundTwo
open Gram PairBounds

def SameEdge (a b : Pair) : Prop := a = b ∨ a = (b.2,b.1)

private theorem same_value {x : Pair → Int} (symm : ∀ a b, x (a,b) = x (b,a))
    {a b} (h : SameEdge a b) : x a = x b := by
  obtain h | h := h
  · rw [h]
  · rw [h]; exact symm _ _

private theorem single_le_sum {f : α → Int} {a : α} {xs : List α}
    (nn : ∀ i ∈ xs, 0 ≤ f i) (mem : a ∈ xs) : f a ≤ total xs f := by
  induction xs with
  | nil => simp at mem
  | cons hd tl ih =>
    change f a ≤ f hd + total tl f
    have nn' : ∀ i ∈ tl, 0 ≤ f i := fun i hi => nn i (by simp [hi])
    rcases List.mem_cons.mp mem with eq | hm
    · subst a; have := sum_nonneg tl nn'; omega
    · have := ih nn' hm; have := nn hd (by simp); omega

/-- A single centered quadratic form suffices for all choices of edge pair.
Each edge is stored in one orientation, and either orientation may be queried. -/
theorem integerCertificate_of_dispersion (ts : List WeightedTriangle) (classes : List (List Pair))
    (c : Int) (hc : 0 ≤ c) (limit : classes.flatten.length ≤ 50000)
    (cover : ∀ e f, CorePair e → CorePair f → pairIndex e = pairIndex f →
      ∃ g ∈ classes, ∃ a ∈ g, ∃ b ∈ g, SameEdge e a ∧ SameEdge f b ∧ 200000 ≤ c*g.length)
    (lower : ∀ x : Pair → Int, (∀ a b, x (a,b) = x (b,a)) →
      c * total classes (fun g => dispersion g x) ≤
      2*(ts.map (energyTerm x)).sum + 4*(classes.flatten.map (fun e => (x e)^2)).sum) :
    IntegerCertificate := by
  refine ⟨ts,classes.flatten,limit,?_⟩
  intro x symm e f he hf hi
  obtain ⟨g,mem,a,ha,b,hb,ea,fb,sz⟩ := cover e f he hf hi
  rw [same_value symm ea,same_value symm fb]
  have bound := pair_bound g x ha hb
  have pos : 0 ≤ (x a - x b)^2 := by
    rw [Int.pow_succ,Int.pow_one]
    by_cases h : 0 ≤ x a - x b
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h₁ := Int.mul_le_mul_of_nonneg_right sz pos
  have h₂ := Int.mul_le_mul_of_nonneg_left bound hc
  have h₃ := Int.mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun g => dispersion g x) (fun g _ => dispersion_nonneg g x) mem) hc
  rw [Int.mul_assoc] at h₁
  exact Int.le_trans h₁ (Int.le_trans h₂ (Int.le_trans h₃ (lower x symm)))

end Folkman.Solution.RoundTwo
