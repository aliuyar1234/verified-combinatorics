import ArnouxRauzy.Cyclic

set_option linter.style.header false

/-! A single modular position sum reads the phase of a standard AR block. -/

namespace ArnouxRauzy

variable {d : Nat}

def letterWeight (h : Fin d → ℤ) (w : List (Fin d)) : ℤ := (w.map h).sum

/-- The sum of zero-based positions, with each occurrence weighted by its letter. -/
def weightedPosition (h : Fin d → ℤ) : List (Fin d) → ℤ
  | [] => 0
  | _ :: w => weightedPosition h w + letterWeight h w

theorem weightedPosition_formula (h : Fin d → ℤ) (w : List (Fin d)) :
    weightedPosition h w = ∑ b, h b * (positionSum b 0 w : ℤ) := by
  have mass (x : List (Fin d)) : letterWeight h x = ∑ b, h b * (wordBinom x [b] : ℤ) := by
    induction x with
    | nil => simp [letterWeight, wordBinom]
    | cons a u ih =>
      change h a + letterWeight h u = _
      rw [ih]
      have step (b : Fin d) : h b * (wordBinom (a :: u) [b] : ℤ) =
          (if a = b then h a else 0) + h b * (wordBinom u [b] : ℤ) := by
        by_cases e : a = b <;> simp [wordBinom, e, mul_add]
      simp [step, Finset.sum_add_distrib]
  induction w with
  | nil => simp [weightedPosition, positionSum]
  | cons a w ih =>
    have shift (b : Fin d) : positionSum b 0 (a :: w) = positionSum b 0 w + wordBinom w [b] := by
      simp [positionSum, positionSum_formula, Nat.add_comm]
    simp [weightedPosition, ih, mass, shift, mul_add, Finset.sum_add_distrib]

/-- The integer weights dual to the chosen column of the directive incidence matrix. -/
def phaseWeight : List (Fin d) → Fin d → Fin d → ℤ
  | [], a, b => if b = a then 1 else 0
  | c :: ds, a, b =>
    if b = c then phaseWeight ds a c else phaseWeight ds a b - phaseWeight ds a c

private theorem phase_mass (ds : List (Fin d)) (a : Fin d) (w : List (Fin d)) :
    letterWeight (phaseWeight ds a) (arCompose ds w) = wordBinom w [a] := by
  induction ds with
  | nil =>
    induction w with
    | nil => rfl
    | cons b u ih =>
      change (if b = a then 1 else 0 : ℤ) + letterWeight (phaseWeight [] a) u = _
      change letterWeight (phaseWeight [] a) u = _ at ih
      by_cases eq : b = a <;> simp [wordBinom, eq, ih]
  | cons c ds ih =>
    have lift (v : List (Fin d)) :
        letterWeight (phaseWeight (c :: ds) a) (arMorph c v) =
          letterWeight (phaseWeight ds a) v := by
      induction v with
      | nil => rfl
      | cons b v iv =>
        by_cases eq : b = c <;>
          simp [eq, letterWeight, phaseWeight] at iv ⊢ <;> omega
    exact (lift _).trans ih

private theorem weight_append (h : Fin d → ℤ) (u v : List (Fin d)) :
    letterWeight h (u ++ v) = letterWeight h u + letterWeight h v := by simp [letterWeight]

private theorem moment_append (h : Fin d → ℤ) (u v : List (Fin d)) :
    weightedPosition h (u ++ v) =
      weightedPosition h u + weightedPosition h v + u.length * letterWeight h v := by
  induction u with
  | nil => simp [weightedPosition]
  | cons a u ih =>
    simp only [List.cons_append, weightedPosition, ih, weight_append, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

/-- At rotation i, the scalar residue is the initial residue minus i. -/
theorem standard_block_phase (ds : List (Fin d)) (a : Fin d) (i : Nat)
    (le : i ≤ (arCompose ds [a]).length) :
    let w := arCompose ds [a]
    (weightedPosition (phaseWeight ds a) (w.rotate i) : ZMod w.length) + i =
      (weightedPosition (phaseWeight ds a) w : ZMod w.length) := by
  let w := arCompose ds [a]
  let h := phaseWeight ds a
  change (weightedPosition h (w.rotate i) : ZMod w.length) + i = _
  let x := w.take i
  let y := w.drop i
  have split : x ++ y = w := List.take_append_drop i w
  have rot : w.rotate i = y ++ x := List.rotate_eq_drop_append_take le
  have mass : letterWeight h x + letterWeight h y = 1 := by
    rw [← weight_append, split]
    simpa [h, w, wordBinom] using phase_mass ds a [a]
  have lx : x.length = i := by simp [x, w, le]
  have len : x.length + y.length = w.length := by simpa using congrArg List.length split
  have e : weightedPosition h (w.rotate i) + i =
      weightedPosition h w + (w.length : ℤ) * letterWeight h x := by
    calc
      _ = weightedPosition h (y ++ x) +
          (x.length : ℤ) * (letterWeight h x + letterWeight h y) := by rw [rot, lx, mass]; simp
      _ = weightedPosition h (x ++ y) + ((x.length : ℤ) + y.length) * letterWeight h x := by
        rw [moment_append, moment_append]
        ring
      _ = _ := by rw [split, ← Nat.cast_add, len]
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod w.length)) e

private theorem phase_injective {n : Nat} (g : Fin n → ZMod n) (base : ZMod n)
    (phase : ∀ i, g i + (i.val : ZMod n) = base) : Function.Injective g := by
  intro i j eq
  have pi := phase i
  rw [eq] at pi
  have e : (i.val : ZMod n) = j.val := add_left_cancel (pi.trans (phase j).symm)
  exact Fin.ext (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] using congrArg ZMod.val e)

theorem arPrefix_rotation_family {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    (k : Nat) :
    let w := arPrefix Δ k
    let h := phaseWeight ((List.range k).map Δ) (Δ k)
    (∀ i, IsARFactor Δ (w.rotate i)) ∧
      Function.Injective (fun i : Fin w.length ↦
        (weightedPosition h (w.rotate i.val) : ZMod w.length)) := by
  refine ⟨rotations_of_square (arPrefix_square hd valid k), ?_⟩
  apply phase_injective _
    (weightedPosition (phaseWeight ((List.range k).map Δ) (Δ k)) (arPrefix Δ k))
  intro i
  exact standard_block_phase ((List.range k).map Δ) (Δ k) i.val i.isLt.le

theorem arPrefix_unbounded {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    (N : Nat) : ∃ k, N ≤ (arPrefix Δ k).length := by
  induction N with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨k, le⟩ := ih
    obtain ⟨j, s, ne, eq⟩ := arPrefix_strict_extension hd valid k
    refine ⟨j, ?_⟩
    rw [eq, List.length_append]
    have := List.length_pos_of_ne_nil ne
    omega

end ArnouxRauzy
