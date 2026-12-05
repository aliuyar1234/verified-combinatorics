import Folkman.Gram

namespace Folkman.Solution.PackedLanes

/-- Coefficient zero occupies the least significant digit. -/
def pack (b : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + b * pack b n (fun j => f (j+1))

theorem pack_add (b : Int) (n : Nat) (f g : Nat → Int) :
    pack b n (fun j => f j + g j) = pack b n f + pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack,ih]; grind

theorem pack_mul (b : Int) (n : Nat) (c : Int) (f : Nat → Int) :
    pack b n (fun j => c*f j) = c*pack b n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; grind

theorem pack_zero (b : Int) (n : Nat) : pack b n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [pack,ih]

def ones (b n : Nat) : Nat := (b^n-1)/(b-1)

private theorem geom (b : Nat) (hb : 1 < b) (n : Nat) :
    b^n = (b-1)*(ones b n)+1 := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have h : b^(n+1)-1 = (b-1)*(1+b*ones b n) := by
      rw [Nat.pow_succ,ih]; have hb' : b-1+1=b := by omega
      grind
    change b^(n+1) = (b-1)*((b^(n+1)-1)/(b-1))+1
    rw [h,Nat.mul_div_cancel_left _ (by omega)]
    have hp : 0 < b^(n+1) := Nat.pow_pos (by omega)
    omega

theorem ones_succ (b : Nat) (hb : 1 < b) (n : Nat) : ones b (n+1) = 1+b*ones b n := by
  have p := geom b hb n
  have q := geom b hb (n+1)
  rw [Nat.pow_succ,p] at q
  have hb' : b-1+1=b := by omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega)
  grind

theorem pack_const (b n : Nat) (hb : 1 < b) (c : Int) :
    pack b n (fun _ => c) = c*(ones b n : Nat) := by
  induction n with
  | zero => simp [pack,ones]
  | succ n ih => rw [pack,ih,ones_succ b hb]; push_cast; grind

def digit (b z j : Nat) : Nat := z/b^j%b

private theorem digit_zero (b z : Nat) : digit b z 0 = z%b := by simp [digit]
private theorem digit_succ (b z j : Nat) : digit b z (j+1) = digit b (z/b) j := by
  simp [digit,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

private theorem pack_nonneg (b n : Nat) (f : Nat → Int) (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ pack b n f := by
  induction n generalizing f with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg (h 0 (by omega)) (Int.mul_nonneg (by omega)
       (ih _ (fun j hj => h (j+1) (by omega))))

theorem digit_pack (b n : Nat) (hb : 1 < b) (f : Nat → Int)
    (bounds : ∀ i < n, 0 ≤ f i ∧ f i < b) (j : Nat) (hj : j < n) :
    (digit b (pack b n f).toNat j : Int) = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    let t := pack b n (fun k => f (k+1))
    have h0 := bounds 0 (by omega)
    have ht : 0 ≤ t := pack_nonneg b n _ (fun k hk => (bounds (k+1) (by omega)).1)
    have hf : (f 0).toNat < b := by omega
    have cast : (pack b (n+1) f).toNat = (f 0).toNat + b*t.toNat := by
      change (f 0 + (b : Int)*t).toNat = _
      rw [Int.toNat_add h0.1 (Int.mul_nonneg (by omega) ht),Int.toNat_mul (by omega) ht]; rfl
    rw [cast]
    cases j with
    | zero => rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf]; omega
    | succ j =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hf,Nat.zero_add]
      exact ih _ (fun k hk => bounds (k+1) (by omega)) j (by omega)

/-- The packing of the digits of a natural number truncated to the specified width. -/
theorem pack_digit (b n z : Nat) (_hb : 1 < b) :
    pack b n (fun j => (digit b z j : Nat)) = (z % b^n : Nat) := by
  induction n generalizing z with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,digit_zero]; simp only [digit_succ,ih]
    have h := Nat.mod_mul (x := z) (a := b) (b := b^n)
    rw [Nat.pow_succ,Nat.mul_comm (b^n) b,h]; push_cast; rfl

/-- Bitwise masking a packed number bounds all its digits at once. -/
theorem digit_le_of_mask (w z mask j : Nat) (h : z &&& mask = z) :
    digit (2^w) z j ≤ digit (2^w) mask j := by
  have get (t : Nat) : digit (2^w) t j = (t >>> (w*j)) % 2^w := by
    simp [digit,Nat.pow_mul,Nat.shiftRight_eq_div_pow]
  rw [get,get,← h,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  exact Nat.and_le_right

theorem const_digit (b n c j : Nat) (hb : 1 < b) (hc : c < b) (hj : j < n) :
    digit b (c*ones b n) j = c := by
  have t := digit_pack b n hb (fun _ => (c : Int)) (fun _ _ => ⟨by omega,by omega⟩) j hj
  rw [pack_const b n hb] at t
  rw [← Int.natCast_mul] at t
  exact_mod_cast t

def marker (b h n start : Nat) := (h * ones b (n-start))*b^start

private theorem marker_digit (b h n start j : Nat) (hb : 1 < b) (hh : h < b)
    (hs : start ≤ j) (hj : j < n) : digit b (marker b h n start) j = h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [digit,marker,Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
  exact const_digit b (n-start) h k hb hh (by omega)

/-- One high bit per selected digit gives a simultaneous lower bound on those
coefficients. The separate wide bound prevents carries between digits. -/
theorem lower_lanes (w n start : Nat) (f : Nat → Int) (e : Int)
    (hw : 1 < 2^w) (h : Nat) (hh : h < 2^w)
    (wide : ∀ j < n, 0 ≤ f j + (h+e) ∧ f j + (h+e) < (2^w : Nat))
    (check : let b := 2^w; let m := marker b h n start
             m &&& (pack b n f + (h+e)*(ones b n : Nat)).toNat = m)
    (j : Nat) (hs : start ≤ j) (hj : j < n) : -e ≤ f j := by
  have cmp := digit_le_of_mask w (marker (2^w) h n start) _ j check
  rw [marker_digit _ _ _ _ _ hw hh hs hj] at cmp
  have val := digit_pack (2^w) n hw (fun k => f k+(h+e)) wide j hj
  rw [pack_add,pack_const _ _ hw] at val
  omega

/-- A nonnegative packed hint can be read as biased signed digits. -/
theorem biased_row (b n z bias : Nat) (hb : 1 < b) (hz : z < b^n) :
    pack b n (fun j => (digit b z j : Int)-(bias : Int)) = (z : Int)-(bias*ones b n : Nat) := by
  change pack b n (fun j => (digit b z j : Int) + -(bias : Int)) = _
  rw [pack_add,pack_digit b n z hb,pack_const _ _ hb,Nat.mod_eq_of_lt hz]
  push_cast; grind

end Folkman.Solution.PackedLanes
