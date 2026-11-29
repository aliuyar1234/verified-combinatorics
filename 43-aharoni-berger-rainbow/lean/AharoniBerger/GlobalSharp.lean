import AharoniBerger.Global

namespace AharoniBerger.Cycle

def next (x : Fin (t+1)) : Fin (t+1) :=
  if h : x.val < t then ⟨x.val + 1, by omega⟩ else 0

private theorem next_inj : Function.Injective (@next t) := by
  intro x y eq
  apply Fin.ext
  have eqv := congrArg Fin.val eq
  simp only [next] at eqv
  split at eqv <;> split at eqv <;> simp at eqv <;> omega

private theorem next_ne (ht : 0 < t) (x : Fin (t+1)) : next x ≠ x := by
  intro eq
  have := congrArg Fin.val eq
  simp only [next] at this
  split at this <;> simp at this <;> omega

private theorem cycle_induction {P : Fin (t+1) → Prop} (step : ∀ x, P x → P (next x))
    {x : Fin (t+1)} (hx : P x) : ∀ y, P y := by
  have ascend (z : Fin (t+1)) (hz : P z) :
      ∀ d (hd : z.val + d ≤ t), P ⟨z.val + d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa using hz
    | succ d ih =>
      intro hd
      have H := step _ (ih (by omega))
      simpa [next, show z.val + d < t by omega, Nat.add_assoc] using H
  have hlast : P (Fin.last t) := by
    have H := ascend x hx (t-x.val) (by omega)
    have he : (⟨x.val + (t-x.val), by omega⟩ : Fin (t+1)) = Fin.last t := Fin.ext (by simp; omega)
    exact he ▸ H
  have hzero : P 0 := by simpa [next] using step _ hlast
  intro y
  simpa using ascend 0 hzero y.val (by simp; omega)

/-- Copies of the two alternating perfect matchings of a single even cycle. -/
def family (a b t : Nat) : MatchingFamily (a+b) (t+1) (t+1) (t+1) where
  edge c i := (i, if c.val < a then i else next i)
  left_inj _ _ _ h := h
  right_inj c i j h := by
    dsimp only
    split <;> first | exact h | exact fun eq => h (next_inj eq)

private theorem surjective_of_injective {k : Nat} (f : Fin (k+1) → Fin (k+1))
    (hf : Function.Injective f) : Function.Surjective f := by
  intro z
  apply Classical.byContradiction
  intro no
  have miss (x : Fin (k+1)) : (f x).val ≠ z.val := fun eq => no ⟨x, Fin.ext eq⟩
  let g (x : Fin (k+1)) : Fin k :=
    ⟨if (f x).val < z.val then (f x).val else (f x).val - 1, by
      have := miss x
      have := (f x).isLt
      have := z.isLt
      split <;> omega⟩
  have gi : Function.Injective g := by
    intro x y eq
    apply hf
    apply Fin.ext
    have he := congrArg Fin.val eq
    change (if (f x).val < z.val then _ else _) = (if (f y).val < z.val then _ else _) at he
    have mx := miss x
    have my := miss y
    split at he <;> split at he <;> omega
  have := Helpers.fin_le_of_injective g gi
  omega

/-- A perfect matching around the cycle uses only one of its two alternating
patterns. Neither pattern has enough colors if each is repeated at most t times. -/
theorem cycle_obstruction (ht : 0 < t) (ha : a ≤ t) (hb : b ≤ t) :
    ¬ (family a b t).HasPartialRainbow (t+1) := by
  classical
  rintro ⟨col, pick, hc, he⟩
  have pi : Function.Injective pick := by
    intro i j eq
    exact Classical.byContradiction fun hij => (he i j hij).1 eq
  have ps := surjective_of_injective pick pi
  let slot (x : Fin (t+1)) := (ps x).choose
  have pick_slot (x : Fin (t+1)) : pick (slot x) = x := (ps x).choose_spec
  let color (x : Fin (t+1)) := col (slot x)
  have si : Function.Injective slot := by
    intro x y eq
    exact (pick_slot x).symm.trans ((congrArg pick eq).trans (pick_slot y))
  have ci : Function.Injective color := by
    intro x y eq
    apply si
    exact Classical.byContradiction fun h => hc _ _ h eq
  have forward (x : Fin (t+1)) (hx : ¬ (color x).val < a) : ¬ (color (next x)).val < a := by
    intro hy
    have ne : slot x ≠ slot (next x) := fun eq => next_ne ht x (si eq).symm
    have clash := (he _ _ ne).2
    change (if (color x).val < a then pick (slot x) else next (pick (slot x))) ≠
      (if (color (next x)).val < a then pick (slot (next x)) else next (pick (slot (next x)))) at clash
    simp [hx, hy, pick_slot] at clash
  by_cases high : ∃ x, ¬ (color x).val < a
  · obtain ⟨x,hx⟩ := high
    have allHigh := cycle_induction forward hx
    let g (y : Fin (t+1)) : Fin b := ⟨(color y).val - a, by
      have := allHigh y
      have := (color y).isLt
      omega⟩
    have gi : Function.Injective g := by
      intro i j eq
      apply ci
      apply Fin.ext
      have := congrArg Fin.val eq
      change (color i).val - a = (color j).val - a at this
      have := allHigh i
      have := allHigh j
      omega
    have := Helpers.fin_le_of_injective g gi
    omega
  · let g (x : Fin (t+1)) : Fin a :=
      ⟨(color x).val, Classical.byContradiction fun hx => high ⟨x,hx⟩⟩
    have gi : Function.Injective g := fun _ _ eq => ci (Fin.ext (congrArg (fun v : Fin a => v.val) eq))
    have := Helpers.fin_le_of_injective g gi
    omega

end AharoniBerger.Cycle

namespace AharoniBerger.Solution

theorem drisko_sharp (n : Nat) (hn : 2 ≤ n) :
    ∃ F : MatchingFamily (2*n-2) n n n, ¬ F.HasPartialRainbow n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
  rw [show 2*(t+1)-2 = t+t by omega]
  exact ⟨Cycle.family t t t, Cycle.cycle_obstruction (by omega) (by omega) (by omega)⟩

theorem ab_size_sharp (n : Nat) (hn : 2 ≤ n) : ¬ AharoniBergerAt n n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
  intro allFamilies
  obtain ⟨pick, hp⟩ := allFamilies _ _ (Cycle.family t 1 t)
  exact Cycle.cycle_obstruction (by omega : 0 < t) (Nat.le_refl t) (by omega : 1 ≤ t)
    ⟨id, pick, fun _ _ h => h, hp⟩

end AharoniBerger.Solution
