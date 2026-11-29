import MMSConjecture.Averaging

namespace MMSConjecture

theorem countAt_perm {a b : List Int} (hp : a.Perm b) (k : Nat) (t : Int) :
    countAt k a t = countAt k b t := by
  induction hp generalizing k t with
  | nil => rfl
  | cons w hp ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [count_step,ih]
  | swap w v ws =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        simp only [count_step]
        have h (s : List Int) (u : Int) : countAt 0 s u = countAt 0 [] u := by simp [countAt,sublistsOfLen]
        rw [h (w::ws),h (v::ws),h ws,h ws]; omega
      | succ k =>
        simp only [count_step]
        rw [show t+v+w = t+w+v by omega]; omega
  | trans _ _ ih₁ ih₂ => exact (ih₁ k t).trans (ih₂ k t)

theorem nonnegKSubsetCount_perm {x y : Fin n → Int}
    (h : ((List.finRange n).map x).Perm ((List.finRange n).map y)) (k : Nat) :
    nonnegKSubsetCount k x = nonnegKSubsetCount k y := by
  rw [← count_weights,← count_weights]
  exact countAt_perm h _ _

theorem list_weights (ws : List Int) :
    (List.finRange ws.length).map ws.get = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- It suffices to prove the bound on descending lists of weights. -/
theorem mms_of_sorted {n k : Nat}
    (h : ∀ ws : List Int, ws.length = n → ws.Pairwise (· ≥ ·) →
      0 ≤ ws.sum → binom (n-1) (k-1) ≤ countAt k ws 0) : MMSHolds n k := by
  intro x hx
  let ws := (List.finRange n).map x
  let sorted := ws.mergeSort (fun a b => decide (a ≥ b))
  have hp : sorted.Perm ws := List.mergeSort_perm _ _
  have hs : sorted.Pairwise (· ≥ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≥ b))
      (fun a b c hab hbc => by simp_all; omega) (fun a b => by simp; omega) ws
    simpa [sorted] using this
  have hb := h sorted (by rw [hp.length_eq]; simp [ws]) hs (by rw [int_sum_perm hp]; exact hx)
  rwa [countAt_perm hp,count_weights] at hb

theorem mms_list_iff {n k : Nat} : MMSHolds n k ↔
    ∀ ws : List Int, ws.length = n → 0 ≤ ws.sum → binom (n-1) (k-1) ≤ countAt k ws 0 := by
  constructor
  · intro h ws hl hw
    subst n
    have hh := h ws.get (by simpa [totalSum,list_weights] using hw)
    rwa [← count_weights,list_weights] at hh
  · intro h x hx
    rw [← count_weights]
    exact h _ (by simp) hx

end MMSConjecture
