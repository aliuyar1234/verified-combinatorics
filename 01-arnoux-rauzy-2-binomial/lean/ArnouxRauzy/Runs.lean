import ArnouxRauzy.Extensions

/-! A uniform, unbounded length range for every directive starting with a constant run. -/

namespace ArnouxRauzy

variable {d : Nat}

def otherCount (a : Fin d) (w : List (Fin d)) : Nat := w.length - wordBinom w [a]

theorem morph_length (a : Fin d) (w : List (Fin d)) :
    (arMorph a w).length = w.length + otherCount a w := by
  have bound (w : List (Fin d)) : wordBinom w [a] ≤ w.length := by
    rw [single_count]; exact List.count_le_length
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases hb : b = a <;>
      simp [hb, otherCount, wordBinom] at ih ⊢ <;> have := bound w <;> omega

theorem constant_run_spacing (k : Nat) (a : Fin d) {u w : List (Fin d)}
    (hu : u <:+: arCompose (List.replicate k a) w) :
    (k + 1) * otherCount a u ≤ u.length + k := by
  induction k generalizing u with
  | zero => simp [otherCount]
  | succ k ih =>
    change u <:+: arMorph a (arCompose (List.replicate k a) w) at hu
    obtain ⟨x, hx, ex⟩ := parse_factor a hu
    have center := (decoded_counts ex).1
    have len := congrArg List.length ex
    simp only [List.length_append, morph_length] at len
    have lp : (leftPad a u).length ≤ 1 := by rcases leftPad_cases a u with h | h <;> simp [h]
    have same : otherCount a u = otherCount a x := by
      unfold otherCount at *
      omega
    have prev := ih hx
    rw [Nat.add_mul, one_mul, same]
    omega

theorem distinct_other_counts {a b c : Fin d} (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c)
    (w : List (Fin d)) : wordBinom w [b] + wordBinom w [c] ≤ otherCount a w := by
  have h : wordBinom w [a] + wordBinom w [b] + wordBinom w [c] ≤ w.length := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      by_cases h : x = a
      · simp [wordBinom, h, Ne.symm ba, Ne.symm ca]; omega
      · by_cases k : x = b
        · simp [wordBinom, k, ba, bc]; omega
        · by_cases e : x = c <;> simp [wordBinom, h, k, e, ca, Ne.symm bc] <;> omega
  unfold otherCount
  omega

theorem small_other_separation {Δ : Nat → Fin d} {a : Fin d} {u v : List (Fin d)}
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v) (few : otherCount a u ≤ 3)
    (h : BinomEquiv 2 u v) : u = v := by
  by_cases big : ∃ b, b ≠ a ∧ 2 ≤ wordBinom u [b]
  · obtain ⟨b, ba, hb⟩ := big
    apply two_repeated_ar a b hu hv _ h
    intro c ca cb
    have := distinct_other_counts ba ca cb.symm u
    omega
  · apply two_repeated_ar a a hu hv _ h
    intro c ca _
    have k : ¬2 ≤ wordBinom u [c] := fun e ↦ big ⟨c, ca, e⟩
    omega

theorem initial_run_separation {Δ : Nat → Fin d} (k : Nat) (a : Fin d)
    (run : ∀ i < k, Δ i = a) {u v : List (Fin d)} (len : u.length ≤ 3 * (k + 1))
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v) (h : BinomEquiv 2 u v) : u = v := by
  apply small_other_separation hu hv (a := a) _ h
  obtain ⟨j, hj⟩ := hu
  have factor := hj.trans (arPrefix_mono Δ (show j ≤ k + j by omega)).isInfix
  have dirs : (List.range k).map Δ = List.replicate k a := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact run i (List.mem_range.mp hi)
  rw [arPrefix_split, dirs] at factor
  have space := constant_run_spacing k a factor
  by_contra! bad
  have := Nat.mul_le_mul_left (k + 1) (show 4 ≤ otherCount a u by omega)
  omega

end ArnouxRauzy
