import InducibilityP4.SevenGram

namespace InducibilityP4.Seven.PackedIdentity

/-- Evaluate a sequence of signed coefficients at a positive integer base. -/
def horner (base : Nat) : Nat → Nat → (Nat → Int) → Int
  | 0, _, _ => 0
  | n+1, j, f => f j + base * horner base n (j+1) f

private theorem coefficient_zero {base : Nat} {x y : Int} (he : x = (base : Int)*y)
    (hb : x.natAbs < base) : x = 0 := by
  by_cases hn : x = 0
  · exact hn
  have hd : (base : Int) ∣ x := ⟨y,he⟩
  have hv := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)
  simp only [Int.natAbs_natCast] at hv
  omega

/-- Equality at one integer point forces equality of all coefficients when every
coefficient of their difference has absolute value below the base. -/
theorem horner_unique (base n j : Nat) (hb : 0 < base) (f g : Nat → Int)
    (he : horner base n j f = horner base n j g)
    (bound : ∀ t, j ≤ t → t < j+n → (f t-g t).natAbs < base) :
    ∀ t, j ≤ t → t < j+n → f t = g t := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    change f j + (base : Int)*horner base n (j+1) f =
      g j + (base : Int)*horner base n (j+1) g at he
    have hd : f j - g j = 0 := by
      apply coefficient_zero (base := base) (y := horner base n (j+1) g - horner base n (j+1) f)
      · rw [Int.mul_sub]; omega
      · exact bound j (by omega) (by omega)
    have hfg : f j = g j := by omega
    have rest : horner base n (j+1) f = horner base n (j+1) g := by
      apply Int.eq_of_mul_eq_mul_left (a := (base : Int)) (by omega)
      omega
    intro t h₁ h₂
    by_cases e : t = j
    · simpa [e] using hfg
    · exact ih (j+1) rest (fun k a b => bound k (by omega) (by omega)) t (by omega) (by omega)

private def signedDigit (w word : Nat) : Int :=
  ((word % 2^w : Nat) : Int) - (2^(w-1) : Nat)

/-- Dot a packed factor row against the integer evaluations of the factor columns. -/
def lin (w : Nat) : Nat → Nat → Nat → (Nat → Int) → Int
  | 0, _, _, _ => 0
  | n+1, offset, word, c => signedDigit w word * c offset +
      lin w n (offset+1) (word >>> w) c

private theorem horner_linear (B n j : Nat) (a : Int) (f g : Nat → Int) :
    horner B n j (fun u => a*f u + g u) = a*horner B n j f + horner B n j g := by
  induction n generalizing j with
  | zero => simp [horner]
  | succ n ih =>
    simp only [horner, ih, Int.mul_add]
    rw [Int.mul_left_comm (B : Int) a]
    ac_rfl

private theorem lin_horner (B n j w rank offset word : Nat) (a : Nat → Nat → Int) :
    lin w rank offset word (fun t => horner B n j (fun u => a t u)) =
      horner B n j (fun u => lin w rank offset word (fun t => a t u)) := by
  induction rank generalizing offset word with
  | zero =>
    change 0 = horner B n j (fun _ => 0)
    induction n generalizing j with
    | zero => rfl
    | succ n ih => simp [horner, ←ih]
  | succ rank ih =>
    simp only [lin, horner_linear, ih]

private theorem lin_dot (w rank offset a b : Nat) :
    lin w rank offset a (fun t => signedDigit w (b >>> (w*t))) =
      dot rank w a (b >>> (w*offset)) := by
  induction rank generalizing offset a with
  | zero => rfl
  | succ rank ih =>
    change signedDigit w a * signedDigit w (b >>> (w*offset)) +
      lin w rank (offset+1) (a >>> w) _ =
      signedDigit w a * signedDigit w (b >>> (w*offset)) +
      dot rank w (a >>> w) ((b >>> (w*offset)) >>> w)
    rw [ih, Nat.mul_succ, Nat.shiftRight_add]

private theorem dot_bound (w rank a b : Nat) :
    (dot rank w a b).natAbs ≤ rank * ((2^w*2)*(2^w*2)) := by
  have digit (z : Nat) : (signedDigit w z).natAbs ≤ 2^w*2 := by
    have h := Int.natAbs_sub_le ((z % 2^w : Nat) : Int) ((2^(w-1) : Nat) : Int)
    simp only [Int.natAbs_natCast] at h
    have m := Nat.mod_lt z (Nat.two_pow_pos w)
    have p := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le w 1)
    unfold signedDigit
    omega
  induction rank generalizing a b with
  | zero => simp [dot, dot.go]
  | succ rank ih =>
    change (signedDigit w a * signedDigit w b + dot rank w (a >>> w) (b >>> w)).natAbs ≤ _
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Nat.succ_mul, Nat.add_comm (rank * _)]
    exact Nat.add_le_add (Nat.mul_le_mul (digit a) (digit b)) (ih _ _)

private theorem entry_bound (m : PackedMatrix) (i j : Nat) :
    (m.entry i j).natAbs ≤ 2^m.width*2 := by
  unfold PackedMatrix.entry
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  simp only [Int.natAbs_natCast]
  have h := Nat.mod_lt ((m.rows[i]?.getD 0) >>> (m.width*j)) (Nat.two_pow_pos m.width)
  have p := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le m.width 1)
  omega

def columnTest (s : SquareData) (B : Nat) (cols : Array Int) (t : Nat) : Bool :=
  cols[t]?.getD 0 == horner B s.flags 0 (fun j => s.factors.entry j t)

def rowTest (s : SquareData) (B : Nat) (cols : Array Int) (i : Nat) : Bool :=
  horner B s.flags 0 (s.gram.entry i) ==
    lin s.factors.width s.rank 0 (s.factors.rows[i]?.getD 0) (fun t => cols[t]?.getD 0)

private theorem lin_congr (w rank pos word : Nat) (f g : Nat → Int)
    (h : ∀ t, pos ≤ t → t < pos+rank → f t = g t) :
    lin w rank pos word f = lin w rank pos word g := by
  induction rank generalizing pos word with
  | zero => rfl
  | succ rank ih =>
    simp only [lin, h pos (by omega) (by omega),
      ih (pos+1) (word >>> w) (fun t a b => h t (by omega) (by omega))]

/-- Verify an entire Gram block with one packed equality per factor column
and one per Gram row. Digit bounds follow from the stored widths. -/
theorem valid_of_packed (s : SquareData) (B : Nat) (cols : Array Int)
    (bound : 2^s.gram.width*2 + s.rank*((2^s.factors.width*2)*(2^s.factors.width*2)) < B)
    (hc : ∀ t : Fin s.rank, columnTest s B cols t = true)
    (hr : ∀ i : Fin s.flags, rowTest s B cols i = true) : s.Valid := by
  intro i j
  let w := s.factors.width
  let a := s.factors.rows[i.val]?.getD 0
  let d (v : Nat) := dot s.rank w a (s.factors.rows[v]?.getD 0)
  have h : horner B s.flags 0 (s.gram.entry i.val) = horner B s.flags 0 d := by
    calc
      _ = lin w s.rank 0 a (fun t => cols[t]?.getD 0) := eq_of_beq (hr i)
      _ = lin w s.rank 0 a (fun t => horner B s.flags 0 (fun v => s.factors.entry v t)) :=
        lin_congr _ _ _ _ _ _ (fun t _ ht => eq_of_beq (hc ⟨t,by omega⟩))
      _ = horner B s.flags 0 (fun v => lin w s.rank 0 a (fun t => s.factors.entry v t)) :=
        lin_horner B s.flags 0 w s.rank 0 a (fun t v => s.factors.entry v t)
      _ = _ := by
        congr 1
        funext v
        simpa [w,d,PackedMatrix.entry,signedDigit] using lin_dot s.factors.width s.rank 0 a (s.factors.rows[v]?.getD 0)
  have eq := horner_unique B s.flags 0 (by omega) _ _ h (fun t _ _ =>
    Nat.lt_of_le_of_lt (Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add
      (entry_bound _ _ _) (dot_bound _ _ _ _))) bound) j.val (Nat.zero_le _) (by omega)
  exact beq_iff_eq.mpr eq

end InducibilityP4.Seven.PackedIdentity
