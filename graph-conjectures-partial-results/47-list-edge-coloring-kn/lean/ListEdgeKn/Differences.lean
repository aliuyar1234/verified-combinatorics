import ListEdgeKn.GridSum

namespace ListEdgeKn.Solution.Interpolation

/-- Integer weights of the d-th forward difference based at a. Repeated
entries at the same point represent separate summands. -/
def differenceWeights : Nat → Nat → Weights
  | 0, a => [(a,1)]
  | d+1, a => differenceWeights d (a+1) ++
      (differenceWeights d a).map (fun (x,b) => (x,-b))

private theorem weighted_append (ws zs : Weights) (f : Nat → Rat) :
    weighted (ws ++ zs) f = weighted ws f + weighted zs f := by
  induction ws with
  | nil => simp [weighted] <;> grind
  | cons ab ws ih => simp only [List.cons_append, weighted, ih] <;> grind

private theorem weighted_neg (W : Weights) (f : Nat → Rat) :
    weighted (W.map (fun (x,b) => (x,-b))) f = -weighted W f := by
  induction W with
  | nil => simp [weighted] <;> grind
  | cons ab ws ih => simp [weighted, ih, Rat.intCast_neg] <;> grind

private def delta (d a : Nat) := weighted (differenceWeights d a)

private theorem delta_step (d a : Nat) (f : Nat → Rat) :
    delta (d+1) a f = delta d (a+1) f - delta d a f := by
  simp only [delta, differenceWeights, weighted_append, weighted_neg] <;> grind

private theorem delta_mul (d a : Nat) (f : Nat → Rat) :
    delta (d+1) a (fun x => (x : Rat) * f x) =
    ((a : Rat) + d + 1) * delta (d+1) a f + ((d : Rat)+1) * delta d a f := by
  induction d generalizing a with
  | zero =>
    rw [delta_step, delta_step]
    simp [delta, differenceWeights, weighted] <;> grind
  | succ d ih =>
    rw [delta_step, ih (a+1), ih a, delta_step (d+1) a f, delta_step d a f]
    have ht := delta_step d (a+1) f
    have hv := delta_step d a f
    grind

private theorem delta_const (d a : Nat) :
    delta (d+1) a (fun _ => 1) = 0 := by
  induction d generalizing a with
  | zero => simp [delta, differenceWeights, weighted] <;> grind
  | succ d ih => rw [delta_step, ih, ih] <;> grind

def factorialRat : Nat → Rat
  | 0 => 1
  | d+1 => ((d : Rat)+1) * factorialRat d

theorem difference_moments (d a e : Nat) (he : e ≤ d) :
    delta d a (fun x => (x : Rat)^e) = if e = d then factorialRat d else 0 := by
  induction e generalizing d a with
  | zero =>
    cases d with
    | zero => simp [delta, differenceWeights, weighted, factorialRat] <;> grind
    | succ d => simpa using delta_const d a
  | succ e ih =>
    cases d with
    | zero => omega
    | succ d =>
      have he' : e ≤ d := by omega
      have hpow (x : Nat) : (x : Rat)^(e+1) = (x : Rat) * (x : Rat)^e := by rw [Rat.pow_succ] <;> grind
      simp only [hpow, delta_mul, ih (d+1) a (by omega), ih d a he', factorialRat]
      split <;> split <;> grind

theorem factorial_nonzero (d : Nat) : factorialRat d ≠ 0 := by
  induction d with
  | zero => decide
  | succ d ih =>
    have h : ((d+1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    simp only [factorialRat]; grind

theorem canonical_moments (d e : Nat) (he : e ≤ d) :
    (factorialRat d)⁻¹ * weighted (differenceWeights d 0) (fun a => (a : Rat)^e) =
      if e = d then 1 else 0 := by
  change _ * delta _ _ _ = _
  rw [difference_moments d 0 e he]
  have := factorial_nonzero d
  split <;> grind

end ListEdgeKn.Solution.Interpolation
