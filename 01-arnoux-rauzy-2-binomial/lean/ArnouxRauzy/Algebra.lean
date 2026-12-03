import ArnouxRauzy.Conjecture
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Scattered pair counts under concatenation, reversal and left AR morphisms. -/

namespace ArnouxRauzy

variable {α : Type*} [DecidableEq α]

theorem two_iff {u v : List α} : BinomEquiv 2 u v ↔
    (∀ b, wordBinom u [b] = wordBinom v [b]) ∧
    (∀ b c, wordBinom u [b, c] = wordBinom v [b, c]) := by
  constructor
  · intro h
    exact ⟨fun b ↦ h [b] (by simp), fun b c ↦ h [b, c] (by simp)⟩
  · rintro ⟨s, p⟩ q hq
    match q with
    | [] => simp [wordBinom]
    | [b] => exact s b
    | [b, c] => exact p b c
    | _ :: _ :: _ :: _ => simp at hq

theorem single_append (u v : List α) (b : α) :
    wordBinom (u ++ v) [b] = wordBinom u [b] + wordBinom v [b] := by
  induction u with
  | nil => simp [wordBinom]
  | cons c u ih => simp [wordBinom, ih, Nat.add_assoc]

theorem pair_append (u v : List α) (b c : α) :
    wordBinom (u ++ v) [b, c] = wordBinom u [b, c] + wordBinom v [b, c] +
      wordBinom u [b] * wordBinom v [c] := by
  induction u with
  | nil => simp [wordBinom]
  | cons a u ih =>
    by_cases h : a = b <;> simp [wordBinom, h, ih, single_append, Nat.add_mul]
    omega

theorem two_cancel (p s u v : List α) :
    BinomEquiv 2 (p ++ u ++ s) (p ++ v ++ s) ↔ BinomEquiv 2 u v := by
  rw [two_iff, two_iff]
  simp only [single_append, pair_append]
  constructor
  · rintro ⟨hs, hp⟩
    have e (b : α) : wordBinom u [b] = wordBinom v [b] := by have := hs b; omega
    refine ⟨e, fun b c ↦ ?_⟩
    specialize hp b c
    rw [e b, e c] at hp
    omega
  · rintro ⟨e, h⟩
    exact ⟨fun b ↦ by rw [e b], fun b c ↦ by rw [e b, e c, h]⟩

theorem single_reverse (u : List α) (b : α) :
    wordBinom u.reverse [b] = wordBinom u [b] := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [single_append, ih, wordBinom, Nat.add_comm]

theorem pair_reverse (u : List α) (b c : α) :
    wordBinom u.reverse [b, c] = wordBinom u [c, b] := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases h : a = c <;> simp [pair_append, single_reverse, ih, wordBinom, h, Nat.add_comm]

theorem two_reverse (u v : List α) :
    BinomEquiv 2 u.reverse v.reverse ↔ BinomEquiv 2 u v := by
  simp only [two_iff, single_reverse, pair_reverse]
  exact and_congr_right fun _ ↦ ⟨fun h b c ↦ h c b, fun h b c ↦ h c b⟩

theorem diagonal (w : List α) (b : α) :
    2 * wordBinom w [b, b] + wordBinom w [b] = wordBinom w [b] ^ 2 := by
  induction w with
  | nil => simp [wordBinom]
  | cons c w ih =>
    by_cases h : c = b <;> simp [wordBinom, h, add_sq, Nat.mul_add] <;> omega

theorem pair_swap (w : List α) {b c : α} (h : b ≠ c) :
    wordBinom w [b, c] + wordBinom w [c, b] = wordBinom w [b] * wordBinom w [c] := by
  induction w with
  | nil => simp [wordBinom]
  | cons a w ih =>
    by_cases hb : a = b
    · subst a
      simp [wordBinom, h, Nat.add_mul, ← ih, Nat.add_assoc]
    · by_cases hc : a = c
      · subst a
        simp [wordBinom, hb, Nat.mul_add, ← ih, Nat.add_left_comm, Nat.add_comm]
      · simpa [wordBinom, hb, hc] using ih

theorem length_eq_sum [Fintype α] (w : List α) : w.length = ∑ b, wordBinom w [b] := by
  induction w with
  | nil => simp [wordBinom]
  | cons c w ih => simp [wordBinom, Finset.sum_add_distrib, ih, Nat.add_comm]

theorem length_of_two [Finite α] {u v : List α} (h : BinomEquiv 2 u v) :
    u.length = v.length := by
  let := Fintype.ofFinite α
  simp [length_eq_sum, (two_iff.mp h).1]

/-- Sum of the positions of occurrences of b, numbering the first position offset. -/
def positionSum (b : α) (offset : Nat) : List α → Nat
  | [] => 0
  | c :: w => (if c = b then offset else 0) + positionSum b (offset + 1) w

theorem positionSum_formula [Fintype α] (b : α) (i : Nat) (w : List α) :
    positionSum b i w = i * wordBinom w [b] + ∑ c, wordBinom w [c, b] := by
  induction w generalizing i with
  | nil => simp [wordBinom, positionSum]
  | cons a w ih =>
    by_cases h : a = b <;>
      simp [positionSum, wordBinom, h, ih, Finset.sum_add_distrib,
        Nat.add_mul, Nat.mul_add] <;> omega

theorem positions_of_two [Finite α] {u v : List α} (h : BinomEquiv 2 u v) (b : α) :
    positionSum b 0 u = positionSum b 0 v := by
  let := Fintype.ofFinite α
  simp [positionSum_formula, (two_iff.mp h).2]

variable {d : Nat}

theorem single_morph_center (a : Fin d) (w : List (Fin d)) :
    wordBinom (arMorph a w) [a] = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => by_cases h : b = a <;> simp [h, wordBinom, ih, Nat.add_comm]

theorem single_morph_other {a b : Fin d} (h : b ≠ a) (w : List (Fin d)) :
    wordBinom (arMorph a w) [b] = wordBinom w [b] := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : c = a <;> simp [hc, Ne.symm h, wordBinom, ih]

theorem pair_morph_other {a b c : Fin d} (hb : b ≠ a) (hc : c ≠ a) (w : List (Fin d)) :
    wordBinom (arMorph a w) [b, c] = wordBinom w [b, c] := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    by_cases hz : z = a <;>
      simp [hz, Ne.symm hb, wordBinom, single_morph_other hc, ih]

theorem pair_morph_right {a b : Fin d} (h : b ≠ a) (w : List (Fin d)) :
    wordBinom (arMorph a w) [b, a] = ∑ c, wordBinom w [b, c] := by
  induction w with
  | nil => simp [wordBinom]
  | cons z w ih =>
    by_cases hz : z = a
    · simp [hz, Ne.symm h, wordBinom, ih]
    · by_cases hzb : z = b <;>
        simp [hz, hzb, h, Ne.symm h, wordBinom, ih, single_morph_center,
          Finset.sum_add_distrib, length_eq_sum]

theorem pair_morph_left {a b : Fin d} (h : b ≠ a) (w : List (Fin d)) :
    wordBinom (arMorph a w) [a, b] = wordBinom w [b] + ∑ c, wordBinom w [c, b] := by
  induction w with
  | nil => simp [wordBinom]
  | cons z w ih =>
    by_cases hz : z = a
    · simp [hz, Ne.symm h, wordBinom, ih, single_morph_other h, Finset.sum_add_distrib]
    · by_cases hzb : z = b <;>
        simp [hz, hzb, wordBinom, ih, single_morph_other h,
          Finset.sum_add_distrib, Nat.add_assoc, h]

private theorem recover_cell {f g : Fin d → Nat} (a : Fin d) (sum : ∑ b, f b = ∑ b, g b)
    (off : ∀ b, b ≠ a → f b = g b) : f a = g a := by
  have e : ∑ b ∈ Finset.univ.erase a, f b = ∑ b ∈ Finset.univ.erase a, g b :=
    Finset.sum_congr rfl fun b hb ↦ off b (Finset.mem_erase.mp hb).1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ a), e] at sum
  omega

theorem two_morph_iff (a : Fin d) (u v : List (Fin d)) :
    BinomEquiv 2 (arMorph a u) (arMorph a v) ↔ BinomEquiv 2 u v := by
  constructor
  · intro h
    obtain ⟨s, p⟩ := two_iff.mp h
    have so (b : Fin d) (hb : b ≠ a) : wordBinom u [b] = wordBinom v [b] := by
      simpa only [single_morph_other hb] using s b
    have sa := recover_cell a (by simpa only [single_morph_center, length_eq_sum] using s a) so
    have po (b c : Fin d) (hb : b ≠ a) (hc : c ≠ a) :
        wordBinom u [b, c] = wordBinom v [b, c] := by
      simpa only [pair_morph_other hb hc] using p b c
    refine two_iff.mpr ⟨fun b ↦ ?_, fun b c ↦ ?_⟩
    · by_cases hb : b = a
      · simpa only [hb] using sa
      · exact so b hb
    · by_cases hb : b = a
      · subst b
        by_cases hc : c = a
        · subst c
          have du := diagonal u a
          have dv := diagonal v a
          rw [sa] at du
          omega
        · apply recover_cell a (f := fun b ↦ wordBinom u [b, c]) (g := fun b ↦ wordBinom v [b, c])
          · have z := p a c
            simp only [pair_morph_left hc, so c hc, Nat.add_left_cancel_iff] at z
            exact z
          · exact fun b hb ↦ po b c hb hc
      · by_cases hc : c = a
        · subst c
          apply recover_cell a (f := fun c ↦ wordBinom u [b, c]) (g := fun c ↦ wordBinom v [b, c])
          · simpa only [pair_morph_right hb] using p b a
          · exact fun c hc ↦ po b c hb hc
        · exact po b c hb hc
  · intro h
    obtain ⟨s, p⟩ := two_iff.mp h
    have sl (b : Fin d) : wordBinom (arMorph a u) [b] = wordBinom (arMorph a v) [b] := by
      by_cases hb : b = a
      · simpa only [hb, single_morph_center] using length_of_two h
      · simpa only [single_morph_other hb] using s b
    refine two_iff.mpr ⟨sl, fun b c ↦ ?_⟩
    by_cases hb : b = a
    · subst b
      by_cases hc : c = a
      · subst c
        have du := diagonal (arMorph a u) a
        have dv := diagonal (arMorph a v) a
        rw [sl] at du
        omega
      · simp [pair_morph_left hc, s, p]
    · by_cases hc : c = a
      · simp [hc, pair_morph_right hb, p]
      · simp [pair_morph_other hb hc, p]

theorem two_compose_iff (ds : List (Fin d)) (u v : List (Fin d)) :
    BinomEquiv 2 (arCompose ds u) (arCompose ds v) ↔ BinomEquiv 2 u v := by
  induction ds with
  | nil => rfl
  | cons a ds ih => simpa only [arCompose, two_morph_iff] using ih

end ArnouxRauzy
