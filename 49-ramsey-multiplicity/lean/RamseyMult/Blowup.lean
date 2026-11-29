import RamseyMult.Defs
import RamseyMult.Four

namespace RamseyMult.Blowup

open ErdosC89b (finSum)

def sumFin (n : Nat) (f : Fin n → Nat) := ((List.finRange n).map f).sum

theorem sumFin_nat (n : Nat) (f : Nat → Nat) :
    finSum n f = sumFin n (fun i => f i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, sumFin, List.finRange_succ_last, List.map_append,
      List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    rfl

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  rw [← sumFin_nat n (fun _ => 0), ErdosC89b.finSum_zero]

private theorem foldAdd (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun s x => s + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sumFilter (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

private theorem filterFold (n : Nat) (p : Fin n → Bool) (f : Fin n → Nat) (a : Nat) :
    ((List.finRange n).filter p).foldl (fun s x => s + f x) a =
      a + sumFin n (fun x => if p x then f x else 0) := by
  rw [foldAdd, sumFilter]; rfl

private theorem ifAdd (p : Bool) (a : Nat) :
    (if p then a+1 else a) = a + (if p then 1 else 0) := by cases p <;> simp

private theorem foldIndicator (n : Nat) (p f : Fin n → Bool) (a : Nat) :
    ((List.finRange n).filter p).foldl (fun s x => if f x then s+1 else s) a =
      a + sumFin n (fun x => if p x then (if f x then 1 else 0) else 0) := by
  have eq : (fun (s : Nat) (x : Fin n) => if f x then s+1 else s) =
      (fun s x => s + (if f x then 1 else 0)) := by funext s x; exact ifAdd ..
  rw [eq]
  exact filterFold n p _ a

theorem count5_eq (n : Nat) (c : Fin n → Fin n → Bool) :
    monoK5Count n c = ErdosC89b.monoK5Count n c := by
  unfold monoK5Count ErdosC89b.monoK5Count ErdosC89b.count5Tuples
  simp only [foldIndicator, filterFold]
  simp only [foldAdd, Nat.zero_add, decide_eq_true_eq]
  change sumFin n _ = _
  simp only [sumFin_nat]
  apply congrArg (sumFin n); funext a
  apply congrArg (sumFin n); funext b
  by_cases hab : a.val < b.val
  · simp only [hab, ↓reduceIte, true_and]
    apply congrArg (sumFin n); funext k
    by_cases hbk : b.val < k.val
    · simp only [hbk, ↓reduceIte, true_and]
      apply congrArg (sumFin n); funext d
      by_cases hkd : k.val < d.val
      · simp only [hkd, ↓reduceIte, true_and]
        apply congrArg (sumFin n); funext e
        by_cases hde : d.val < e.val
        · simp only [hde, e.isLt, and_self, ↓reduceDIte, ↓reduceIte]
          unfold isMonoK5 ErdosC89b.isMonoK5 ErdosC89b.isAllColorK5
          cases c a b <;> simp
        · simp [hde]
      · simp [hkd, sumFin_zero]
    · simp [hbk, sumFin_zero]
  · simp [hab, sumFin_zero]

theorem choose5_eq (n : Nat) : choose5 n = ErdosC89b.choose5 n := by
  unfold choose5
  rw [← ErdosC89b.choose5_formula, Nat.mul_div_cancel_left _ (by decide)]

theorem upper5_of_finite {p q : Nat} (hq : 0 < q)
    (h : ∀ n, 5 ≤ n → ∃ c : Fin n → Fin n → Bool,
      (∀ i j, c i j = c j i) ∧ q * ErdosC89b.monoK5Count n c ≤ p * ErdosC89b.choose5 n) :
    RamseyMultUpper5 p q := by
  refine ⟨hq, fun M _ => ⟨5, fun n hn => ?_⟩⟩
  obtain ⟨c, hs, hc⟩ := h n hn
  refine ⟨c, hs, ?_⟩
  rw [count5_eq, choose5_eq, Nat.mul_comm (ErdosC89b.monoK5Count n c) q]
  calc
    _ ≤ (p * ErdosC89b.choose5 n) * M := Nat.mul_le_mul_right M hc
    _ = (p * M) * ErdosC89b.choose5 n := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem count4_eq (n : Nat) (c : Fin n → Fin n → Bool) :
    monoK4Count n c = Four.monoK4Count n c := by
  unfold monoK4Count Four.monoK4Count Four.count4Tuples
  simp only [foldIndicator, filterFold]
  simp only [foldAdd, Nat.zero_add, decide_eq_true_eq]
  change sumFin n _ = _
  simp only [sumFin_nat]
  apply congrArg (sumFin n); funext a
  apply congrArg (sumFin n); funext b
  by_cases hab : a.val < b.val
  · simp only [hab, ↓reduceIte, true_and]
    apply congrArg (sumFin n); funext k
    by_cases hbk : b.val < k.val
    · simp only [hbk, ↓reduceIte, true_and]
      apply congrArg (sumFin n); funext d
      by_cases hkd : k.val < d.val
      · simp only [hkd, ↓reduceIte, true_and]
        simp only [d.isLt, ↓reduceDIte]
        unfold isMonoK4 Four.isMonoK4 Four.isAllColorK4
        cases c a b <;> simp
      · simp [hkd]
    · simp [hbk, sumFin_zero]
  · simp [hab, sumFin_zero]

theorem choose4_eq (n : Nat) : choose4 n = Four.choose4 n := by
  unfold choose4
  rw [← Four.choose4_formula, Nat.mul_div_cancel_left _ (by decide)]

theorem upper4_of_finite {p q : Nat} (hq : 0 < q)
    (h : ∀ n, 4 ≤ n → ∃ c : Fin n → Fin n → Bool,
      (∀ i j, c i j = c j i) ∧ q * Four.monoK4Count n c ≤ p * Four.choose4 n) :
    RamseyMultUpper4 p q := by
  refine ⟨hq, fun M _ => ⟨4, fun n hn => ?_⟩⟩
  obtain ⟨c, hs, hc⟩ := h n hn
  refine ⟨c, hs, ?_⟩
  rw [count4_eq, choose4_eq, Nat.mul_comm (Four.monoK4Count n c) q]
  calc
    _ ≤ (p * Four.choose4 n) * M := Nat.mul_le_mul_right M hc
    _ = (p * M) * Four.choose4 n := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- A finite uniform table can encode integer part weights by giving a part
    several labels. Every pair probability has common denominator D. -/
theorem graphon4 (m D : Nat) (hm : 0 < m) (hD : 0 < D)
    (w : Nat → Nat → Nat) (hw : ∀ x < m, ∀ y < m, w x y ≤ D) :
    RamseyMultUpper4 (Four.homK4 m w + Four.homK4 m (fun x y => D - w x y)) (D^6*m^4) := by
  apply upper4_of_finite (Nat.mul_pos (Nat.pow_pos hD) (Nat.pow_pos hm))
  intro n _
  obtain ⟨c, hs, hc⟩ := Four.exists_coloring_le_graphon m D hm hD w hw n
  exact ⟨c, hs, by rw [Nat.mul_comm (Four.choose4 n)] at hc; exact hc⟩

theorem graphon5 (m D : Nat) (hm : 0 < m) (hD : 0 < D)
    (w : Nat → Nat → Nat) (hw : ∀ x < m, ∀ y < m, w x y ≤ D) :
    RamseyMultUpper5 (ErdosC89b.homK5 m w + ErdosC89b.homK5 m (fun x y => D - w x y))
      (D^10*m^5) := by
  apply upper5_of_finite (Nat.mul_pos (Nat.pow_pos hD) (Nat.pow_pos hm))
  intro n _
  obtain ⟨c, hs, hc⟩ := ErdosC89b.exists_coloring_le_graphon m D hm hD w hw n
  exact ⟨c, hs, by rw [Nat.mul_comm (ErdosC89b.choose5 n)] at hc; exact hc⟩

end RamseyMult.Blowup
