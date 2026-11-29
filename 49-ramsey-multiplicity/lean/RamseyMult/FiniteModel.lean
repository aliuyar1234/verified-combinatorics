/- Adapted from the pure Init proof by nütz (@cybergenesis621), revision
   a79071215ee6698489da598fcafd4ebf7d978997. See RESULTS.md for attribution. -/
namespace ErdosC89b


/-! ## Section 1: Pure Init Finite Sums, Depth-8 Checkers & Involution Invariance -/

def finSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

def finSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n f + f n

theorem finSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_add (n : Nat) (f g : Nat → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]; omega

theorem finSumInt_add (n : Nat) (f g : Nat → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumInt, ih]; omega

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]

theorem finSumInt_zero (n : Nat) : finSumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumInt, ih]; omega

theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.succ_mul]

theorem finSum_mul_left (n c : Nat) (f : Nat → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.mul_add]

theorem finSum_mul_right (n c : Nat) (f : Nat → Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.add_mul]

theorem finSumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSumInt n (fun i => c * f i) = c * finSumInt n f := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih => simp only [finSumInt, ih, Int.mul_add]

theorem finSumInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    finSumInt n (fun i => f i * c) = finSumInt n f * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih => simp only [finSumInt, ih, Int.add_mul]

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Nat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih => simp only [finSum, ih, finSum_add]

theorem finSumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSumInt m (fun i => finSumInt n (fun j => f i j)) =
    finSumInt n (fun j => finSumInt m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSumInt, finSumInt_zero]
  | succ k ih => simp only [finSumInt, ih, finSumInt_add]

theorem finSum_ofNat (n : Nat) (f : Nat → Nat) :
    Int.ofNat (finSum n f) = finSumInt n (fun i => Int.ofNat (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, finSumInt, ← ih]; rfl

theorem finSum_succ_shift (n : Nat) (f : Nat → Nat) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => rw [finSum, ih, finSum]; omega

theorem finSum_split_add (m k : Nat) (f : Nat → Nat) :
    finSum (m + k) f = finSum m f + finSum k (fun i => f (m + i)) := by
  induction k with
  | zero => simp [finSum]
  | succ j ih =>
    have h1 : m + (j + 1) = (m + j) + 1 := by omega
    rw [h1]; simp only [finSum, ih]; omega

def boolSum (f : Bool → Int) : Int := f false + f true

theorem finSumInt_split_bool (m : Nat) (f : Nat → Int) :
    finSumInt (2 * m) f = finSumInt m (fun i => boolSum (fun b => f (if b then i + m else i))) := by
  have h : ∀ k, finSumInt (m + k) f = finSumInt m f + finSumInt k (fun i => f (i + m)) := by
    intro k
    induction k with
    | zero => simp [finSumInt]
    | succ j ih =>
      have h1 : m + (j + 1) = (m + j) + 1 := by omega
      have h2 : j + m = m + j := by omega
      rw [h1]; simp only [finSumInt, ih, h2]; omega
  have h2m : 2 * m = m + m := by omega
  rw [h2m, h m, ← finSumInt_add]; rfl

theorem finSumInt_boolSum (m : Nat) (f : Nat → Bool → Int) :
    finSumInt m (fun i => boolSum (fun b => f i b)) =
    boolSum (fun b => finSumInt m (fun i => f i b)) :=
  finSumInt_add m (fun i => f i false) (fun i => f i true)

/-! ### Depth-8 Binary Domain Checkers & Sums -/

def checkPow2 (P : Nat → Bool) : Nat → Nat → Bool
  | 0, base => P base
  | k + 1, base => checkPow2 P k base && checkPow2 P k (base + (1 <<< k))

theorem checkPow2_true (P : Nat → Bool) :
    ∀ k base, checkPow2 P k base = true → ∀ i < 2 ^ k, P (base + i) = true := by
  intro k
  induction k with
  | zero =>
    intro base h i hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa [checkPow2] using h
  | succ k ih =>
    intro base h i hi
    simp only [checkPow2, Bool.and_eq_true] at h
    have hhalf : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hlt : i < 2 ^ k
    · exact ih base h.1 i hlt
    · have hsub : i - 2 ^ k < 2 ^ k := by omega
      have hres := ih (base + (1 <<< k)) h.2 (i - 2 ^ k) hsub
      rw [hhalf, Nat.add_assoc, show 2 ^ k + (i - 2 ^ k) = i by omega] at hres
      exact hres

theorem check256_true (P : Nat → Bool) (h : checkPow2 P 8 0 = true) : ∀ x < 256, P x = true := by
  intro x hx
  have := checkPow2_true P 8 0 h x hx
  simpa using this

def sumPow2 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, base => f base
  | k + 1, base => sumPow2 f k base + sumPow2 f k (base + (1 <<< k))

theorem sumPow2_eq_finSum (f : Nat → Nat) :
    ∀ k base, sumPow2 f k base = finSum (2 ^ k) (fun i => f (base + i)) := by
  intro k
  induction k with
  | zero => intro base; simp [sumPow2, finSum]
  | succ k ih =>
    intro base
    have hhalf : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [sumPow2, ih, hhalf, hpow, finSum_split_add]
    congr 1
    apply finSum_congr; intro i _; rw [Nat.add_assoc]

theorem sumPow2_256 (f : Nat → Nat) : sumPow2 f 8 0 = finSum 256 f := by
  rw [sumPow2_eq_finSum]; simp

/-! ### Involution Bijection Invariance for `finSum` and `finSumInt` -/

private def countTrue (n : Nat) (P : Nat → Bool) : Nat :=
  finSum n (fun i => if P i then 1 else 0)

private def maskSum (n : Nat) (P : Nat → Bool) (f : Nat → Nat) : Nat :=
  finSum n (fun i => if P i then f i else 0)

private def maskSumInt (n : Nat) (P : Nat → Bool) (f : Nat → Int) : Int :=
  finSumInt n (fun i => if P i then f i else 0)

private theorem maskSum_clear (n a : Nat) (ha : a < n) (P : Nat → Bool) (hPa : P a = true)
    (f : Nat → Nat) :
    maskSum n P f = f a + maskSum n (fun i => if i == a then false else P i) f := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold maskSum
    simp only [finSum]
    by_cases hka : k = a
    · subst hka
      have hsame : finSum k (fun i => if P i then f i else 0) =
          finSum k (fun i => if (if i == k then false else P i) then f i else 0) := by
        apply finSum_congr
        intro i hi
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        simp [hne]
      rw [hsame]; simp [hPa]; omega
    · have ha' : a < k := by omega
      have hne : (k == a) = false := beq_false_of_ne hka
      have ih' := ih ha'
      unfold maskSum at ih'
      rw [ih']; simp [hne]; omega

private theorem maskSumInt_clear (n a : Nat) (ha : a < n) (P : Nat → Bool) (hPa : P a = true)
    (f : Nat → Int) :
    maskSumInt n P f = f a + maskSumInt n (fun i => if i == a then false else P i) f := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold maskSumInt
    simp only [finSumInt]
    by_cases hka : k = a
    · subst hka
      have hsame : finSumInt k (fun i => if P i then f i else 0) =
          finSumInt k (fun i => if (if i == k then false else P i) then f i else 0) := by
        apply finSumInt_congr
        intro i hi
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        simp [hne]
      rw [hsame]; simp [hPa]; omega
    · have ha' : a < k := by omega
      have hne : (k == a) = false := beq_false_of_ne hka
      have ih' := ih ha'
      unfold maskSumInt at ih'
      rw [ih']; simp [hne]; omega

private theorem exists_true_of_countTrue_pos (n : Nat) (P : Nat → Bool) (h : 0 < countTrue n P) :
    ∃ a, a < n ∧ P a = true := by
  induction n with
  | zero => unfold countTrue at h; simp [finSum] at h
  | succ k ih =>
    unfold countTrue at h; simp only [finSum] at h
    cases hPk : P k with
    | true => exact ⟨k, Nat.lt_succ_self k, hPk⟩
    | false =>
      rw [hPk] at h; simp at h
      have ⟨a, ha, hPa⟩ := ih h
      exact ⟨a, Nat.lt_succ_of_lt ha, hPa⟩

private theorem maskSum_eq_zero_of_countTrue_zero (n : Nat) (P : Nat → Bool)
    (h : countTrue n P = 0) (f : Nat → Nat) : maskSum n P f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countTrue at h; simp only [finSum] at h
    unfold maskSum; simp only [finSum]
    cases hPk : P k with
    | true => rw [hPk] at h; simp at h
    | false =>
      rw [hPk] at h; simp at h
      have ih' := ih h
      unfold maskSum at ih'
      rw [ih']; simp

private theorem maskSumInt_eq_zero_of_countTrue_zero (n : Nat) (P : Nat → Bool)
    (h : countTrue n P = 0) (f : Nat → Int) : maskSumInt n P f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countTrue at h; simp only [finSum] at h
    unfold maskSumInt; simp only [finSumInt]
    cases hPk : P k with
    | true => rw [hPk] at h; simp at h
    | false =>
      rw [hPk] at h; simp at h
      have ih' := ih h
      unfold maskSumInt at ih'
      rw [ih']; simp

private theorem maskSum_involution_aux (n : Nat) (g : Nat → Nat)
    (hg_lt : ∀ i < n, g i < n) (hg_inv : ∀ i < n, g (g i) = i)
    (f : Nat → Nat) :
    ∀ c (P : Nat → Bool), countTrue n P ≤ c →
      (∀ i < n, P (g i) = P i) →
      maskSum n P (fun i => f (g i)) = maskSum n P f := by
  intro c
  induction c with
  | zero =>
    intro P hc _
    have h0 : countTrue n P = 0 := by omega
    rw [maskSum_eq_zero_of_countTrue_zero n P h0, maskSum_eq_zero_of_countTrue_zero n P h0]
  | succ c ih =>
    intro P hc hPinv
    by_cases hz : countTrue n P = 0
    · rw [maskSum_eq_zero_of_countTrue_zero n P hz, maskSum_eq_zero_of_countTrue_zero n P hz]
    · have hpos : 0 < countTrue n P := by omega
      have ⟨a, ha, hPa⟩ := exists_true_of_countTrue_pos n P hpos
      let P1 : Nat → Bool := fun i => if i == a then false else P i
      have hc1 : countTrue n P = 1 + countTrue n P1 := maskSum_clear n a ha P hPa (fun _ => 1)
      by_cases hga : g a = a
      · rw [maskSum_clear n a ha P hPa (fun i => f (g i)),
            maskSum_clear n a ha P hPa f, hga]
        have hP1inv : ∀ i < n, P1 (g i) = P1 i := by
          intro i hi; dsimp only [P1]
          by_cases hia : i = a
          · subst hia; simp [hga]
          · have hgne : g i ≠ a := fun heq => hia (by
              have := congrArg g heq; rw [hg_inv i hi, hga] at this; exact this)
            simp [beq_false_of_ne hia, beq_false_of_ne hgne, hPinv i hi]
        have hih := ih P1 (by omega) hP1inv
        change f a + maskSum n P1 (fun i => f (g i)) = f a + maskSum n P1 f
        rw [hih]
      · have hga_lt : g a < n := hg_lt a ha
        have hP1ga : P1 (g a) = true := by
          dsimp only [P1]; rw [beq_false_of_ne hga, hPinv a ha, hPa]; rfl
        let P2 : Nat → Bool := fun i => if i == g a then false else P1 i
        have hc2 : countTrue n P1 = 1 + countTrue n P2 := maskSum_clear n (g a) hga_lt P1 hP1ga (fun _ => 1)
        have h1L := maskSum_clear n a ha P hPa (fun i => f (g i))
        have h2L := maskSum_clear n (g a) hga_lt P1 hP1ga (fun i => f (g i))
        have h1R := maskSum_clear n a ha P hPa f
        have h2R := maskSum_clear n (g a) hga_lt P1 hP1ga f
        have hP2inv : ∀ i < n, P2 (g i) = P2 i := by
          intro i hi; dsimp only [P2, P1]
          by_cases hia : i = a
          · subst hia; simp
          · by_cases higa : i = g a
            · subst higa
              have hne2 : a ≠ g a := fun heq => hga heq.symm
              simp [hg_inv a ha, beq_false_of_ne hne2]
            · have hg1 : g i ≠ a := fun heq => higa (by rw [← hg_inv i hi, heq])
              have hg2 : g i ≠ g a := fun heq => hia (by
                have := congrArg g heq; rw [hg_inv i hi, hg_inv a ha] at this; exact this)
              simp [beq_false_of_ne hia, beq_false_of_ne higa, beq_false_of_ne hg1, beq_false_of_ne hg2, hPinv i hi]
        have hih := ih P2 (by omega) hP2inv
        change maskSum n P (fun i => f (g i)) = maskSum n P f
        rw [h1L]; change f (g a) + maskSum n P1 (fun i => f (g i)) = _
        rw [h2L, hg_inv a ha]; change f (g a) + (f a + maskSum n P2 (fun i => f (g i))) = _
        rw [h1R]; change _ = f a + maskSum n P1 f
        rw [h2R]; change _ = f a + (f (g a) + maskSum n P2 f)
        rw [hih]; omega

theorem finSum_involution (n : Nat) (g : Nat → Nat)
    (hg_lt : ∀ i < n, g i < n) (hg_inv : ∀ i < n, g (g i) = i) (f : Nat → Nat) :
    finSum n (fun i => f (g i)) = finSum n f := by
  have h := maskSum_involution_aux n g hg_lt hg_inv f n (fun _ => true)
    (by unfold countTrue; rw [finSum_const]; simp) (fun _ _ => rfl)
  unfold maskSum at h
  simpa using h

private theorem maskSumInt_involution_aux (n : Nat) (g : Nat → Nat)
    (hg_lt : ∀ i < n, g i < n) (hg_inv : ∀ i < n, g (g i) = i)
    (f : Nat → Int) :
    ∀ c (P : Nat → Bool), countTrue n P ≤ c →
      (∀ i < n, P (g i) = P i) →
      maskSumInt n P (fun i => f (g i)) = maskSumInt n P f := by
  intro c
  induction c with
  | zero =>
    intro P hc _
    have h0 : countTrue n P = 0 := by omega
    rw [maskSumInt_eq_zero_of_countTrue_zero n P h0, maskSumInt_eq_zero_of_countTrue_zero n P h0]
  | succ c ih =>
    intro P hc hPinv
    by_cases hz : countTrue n P = 0
    · rw [maskSumInt_eq_zero_of_countTrue_zero n P hz, maskSumInt_eq_zero_of_countTrue_zero n P hz]
    · have hpos : 0 < countTrue n P := by omega
      have ⟨a, ha, hPa⟩ := exists_true_of_countTrue_pos n P hpos
      let P1 : Nat → Bool := fun i => if i == a then false else P i
      have hc1 : countTrue n P = 1 + countTrue n P1 := maskSum_clear n a ha P hPa (fun _ => 1)
      by_cases hga : g a = a
      · rw [maskSumInt_clear n a ha P hPa (fun i => f (g i)),
            maskSumInt_clear n a ha P hPa f, hga]
        have hP1inv : ∀ i < n, P1 (g i) = P1 i := by
          intro i hi; dsimp only [P1]
          by_cases hia : i = a
          · subst hia; simp [hga]
          · have hgne : g i ≠ a := fun heq => hia (by
              have := congrArg g heq; rw [hg_inv i hi, hga] at this; exact this)
            simp [beq_false_of_ne hia, beq_false_of_ne hgne, hPinv i hi]
        have hih := ih P1 (by omega) hP1inv
        change f a + maskSumInt n P1 (fun i => f (g i)) = f a + maskSumInt n P1 f
        rw [hih]
      · have hga_lt : g a < n := hg_lt a ha
        have hP1ga : P1 (g a) = true := by
          dsimp only [P1]; rw [beq_false_of_ne hga, hPinv a ha, hPa]; rfl
        let P2 : Nat → Bool := fun i => if i == g a then false else P1 i
        have hc2 : countTrue n P1 = 1 + countTrue n P2 := maskSum_clear n (g a) hga_lt P1 hP1ga (fun _ => 1)
        have h1L := maskSumInt_clear n a ha P hPa (fun i => f (g i))
        have h2L := maskSumInt_clear n (g a) hga_lt P1 hP1ga (fun i => f (g i))
        have h1R := maskSumInt_clear n a ha P hPa f
        have h2R := maskSumInt_clear n (g a) hga_lt P1 hP1ga f
        have hP2inv : ∀ i < n, P2 (g i) = P2 i := by
          intro i hi; dsimp only [P2, P1]
          by_cases hia : i = a
          · subst hia; simp
          · by_cases higa : i = g a
            · subst higa
              have hne2 : a ≠ g a := fun heq => hga heq.symm
              simp [hg_inv a ha, beq_false_of_ne hne2]
            · have hg1 : g i ≠ a := fun heq => higa (by rw [← hg_inv i hi, heq])
              have hg2 : g i ≠ g a := fun heq => hia (by
                have := congrArg g heq; rw [hg_inv i hi, hg_inv a ha] at this; exact this)
              simp [beq_false_of_ne hia, beq_false_of_ne higa, beq_false_of_ne hg1, beq_false_of_ne hg2, hPinv i hi]
        have hih := ih P2 (by omega) hP2inv
        change maskSumInt n P (fun i => f (g i)) = maskSumInt n P f
        rw [h1L]; change f (g a) + maskSumInt n P1 (fun i => f (g i)) = _
        rw [h2L, hg_inv a ha]; change f (g a) + (f a + maskSumInt n P2 (fun i => f (g i))) = _
        rw [h1R]; change _ = f a + maskSumInt n P1 f
        rw [h2R]; change _ = f a + (f (g a) + maskSumInt n P2 f)
        rw [hih]; omega

theorem finSumInt_involution (n : Nat) (g : Nat → Nat)
    (hg_lt : ∀ i < n, g i < n) (hg_inv : ∀ i < n, g (g i) = i) (f : Nat → Int) :
    finSumInt n (fun i => f (g i)) = finSumInt n f := by
  have h := maskSumInt_involution_aux n g hg_lt hg_inv f n (fun _ => true)
    (by unfold countTrue; rw [finSum_const]; simp) (fun _ _ => rfl)
  unfold maskSumInt at h
  simpa using h

/-! ## Section 2: Canonical Monochromatic K_5 Count & Finite Probabilistic Blow-Up Theorem (∀ N ≥ 5) -/

def isAllColorK5 (b : Bool) (c : Fin N → Fin N → Bool) (i0 i1 i2 i3 i4 : Fin N) : Bool :=
  (c i0 i1 == b) && (c i0 i2 == b) && (c i0 i3 == b) && (c i0 i4 == b) &&
  (c i1 i2 == b) && (c i1 i3 == b) && (c i1 i4 == b) &&
  (c i2 i3 == b) && (c i2 i4 == b) && (c i3 i4 == b)

def isMonoK5 (c : Fin N → Fin N → Bool) (i0 i1 i2 i3 i4 : Fin N) : Bool :=
  isAllColorK5 true c i0 i1 i2 i3 i4 || isAllColorK5 false c i0 i1 i2 i3 i4

theorem isMonoK5_add (c : Fin N → Fin N → Bool) (i0 i1 i2 i3 i4 : Fin N) :
    (if isMonoK5 c i0 i1 i2 i3 i4 then 1 else 0) =
    (if isAllColorK5 true c i0 i1 i2 i3 i4 then 1 else 0) +
    (if isAllColorK5 false c i0 i1 i2 i3 i4 then 1 else 0) := by
  unfold isMonoK5 isAllColorK5
  cases c i0 i1 <;> simp

def count5Tuples (N : Nat) (P : Fin N → Fin N → Fin N → Fin N → Fin N → Bool) : Nat :=
  finSum N (fun i0 =>
    finSum N (fun i1 =>
      finSum N (fun i2 =>
        finSum N (fun i3 =>
          finSum N (fun i4 =>
            if h : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < N then
              if P ⟨i0, by omega⟩ ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i3, by omega⟩ ⟨i4, by omega⟩
              then 1 else 0
            else 0)))))

def monoK5Count (N : Nat) (c : Fin N → Fin N → Bool) : Nat :=
  count5Tuples N (isMonoK5 c)

def choose5 (N : Nat) : Nat :=
  count5Tuples N (fun _ _ _ _ _ => true)

def prod10 (W : Nat → Nat → Nat) (x0 x1 x2 x3 x4 : Nat) : Nat :=
  W x0 x1 * W x0 x2 * W x0 x3 * W x0 x4 *
  W x1 x2 * W x1 x3 * W x1 x4 *
  W x2 x3 * W x2 x4 * W x3 x4

def homK5 (M : Nat) (W : Nat → Nat → Nat) : Nat :=
  finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 =>
    finSum M (fun x3 => finSum M (fun x4 => prod10 W x0 x1 x2 x3 x4)))))

def setEdge {N : Nat} (c : Fin N → Fin N → Bool) (u v : Fin N) (b : Bool) :
    Fin N → Fin N → Bool :=
  fun x y => if (x == u && y == v) || (x == v && y == u) then b else c x y

theorem setEdge_sym {N : Nat} (c : Fin N → Fin N → Bool) (hc : ∀ x y, c x y = c y x)
    (u v : Fin N) (b : Bool) : ∀ x y, setEdge c u v b x y = setEdge c u v b y x := by
  intro x y; unfold setEdge
  have hbool : ((x == u && y == v) || (x == v && y == u)) =
               ((y == u && x == v) || (y == v && x == u)) := by
    cases (x == u) <;> cases (y == v) <;> cases (x == v) <;> cases (y == u) <;> rfl
  rw [hbool, hc x y]

theorem setEdge_same {N : Nat} (c : Fin N → Fin N → Bool) (u v : Fin N) (b : Bool) :
    setEdge c u v b u v = b := by
  unfold setEdge; simp

theorem setEdge_other {N : Nat} (c : Fin N → Fin N → Bool) (u v x y : Fin N) (b : Bool)
    (h1 : ¬(x = u ∧ y = v)) (h2 : ¬(x = v ∧ y = u)) :
    setEdge c u v b x y = c x y := by
  unfold setEdge
  have hf : ((x == u && y == v) || (x == v && y == u)) = false := by
    cases hxu : (x == u) <;> cases hyv : (y == v) <;> cases hxv : (x == v) <;> cases hyu : (y == u) <;> simp_all
  rw [hf]; rfl

def edgeWeightSum {N : Nat} (R : Nat → Nat → Nat) (D : Nat) (φ : Fin N → Nat)
    (f : (Fin N → Fin N → Bool) → Nat) :
    List (Fin N × Fin N) → (Fin N → Fin N → Bool) → Nat
  | [], c => f c
  | (u, v) :: es, c =>
    let w := R (φ u) (φ v)
    w * edgeWeightSum R D φ f es (setEdge c u v true) +
    (D - w) * edgeWeightSum R D φ f es (setEdge c u v false)

theorem edgeWeightSum_congr {N : Nat} (R : Nat → Nat → Nat) (D : Nat) (φ : Fin N → Nat)
    (f g : (Fin N → Fin N → Bool) → Nat) (hfg : ∀ c, f c = g c)
    (es : List (Fin N × Fin N)) (c : Fin N → Fin N → Bool) :
    edgeWeightSum R D φ f es c = edgeWeightSum R D φ g es c := by
  induction es generalizing c with
  | nil => exact hfg c
  | cons e es ih => rcases e with ⟨u, v⟩; simp only [edgeWeightSum, ih]

theorem edgeWeightSum_add {N : Nat} (R : Nat → Nat → Nat) (D : Nat) (φ : Fin N → Nat)
    (f g : (Fin N → Fin N → Bool) → Nat) (es : List (Fin N × Fin N)) (c : Fin N → Fin N → Bool) :
    edgeWeightSum R D φ (fun c => f c + g c) es c =
    edgeWeightSum R D φ f es c + edgeWeightSum R D φ g es c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih => rcases e with ⟨u, v⟩; simp only [edgeWeightSum, ih, Nat.mul_add]; omega

theorem edgeWeightSum_finSum {N : Nat} (R : Nat → Nat → Nat) (D : Nat) (φ : Fin N → Nat)
    (k : Nat) (f : Nat → (Fin N → Fin N → Bool) → Nat)
    (es : List (Fin N × Fin N)) (c : Fin N → Fin N → Bool) :
    edgeWeightSum R D φ (fun c => finSum k (fun i => f i c)) es c =
    finSum k (fun i => edgeWeightSum R D φ (f i) es c) := by
  induction k with
  | zero =>
    simp only [finSum]
    induction es generalizing c with
    | nil => rfl
    | cons e es ih => rcases e with ⟨u, v⟩; simp [edgeWeightSum, ih]
  | succ k ih => simp only [finSum, edgeWeightSum_add, ih]

theorem edgeWeightSum_exists {N : Nat} (R : Nat → Nat → Nat) (D : Nat)
    (φ : Fin N → Nat) (hLe : ∀ x y, R (φ x) (φ y) ≤ D)
    (f : (Fin N → Fin N → Bool) → Nat) (es : List (Fin N × Fin N))
    (c0 : Fin N → Fin N → Bool) (hc0 : ∀ x y, c0 x y = c0 y x) :
    ∃ c, (∀ x y, c x y = c y x) ∧ D ^ es.length * f c ≤ edgeWeightSum R D φ f es c0 := by
  induction es generalizing c0 with
  | nil => exact ⟨c0, hc0, by simp [edgeWeightSum]⟩
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    have ⟨c1, hs1, h1⟩ := ih (setEdge c0 u v true) (setEdge_sym c0 hc0 u v true)
    have ⟨c2, hs2, h2⟩ := ih (setEdge c0 u v false) (setEdge_sym c0 hc0 u v false)
    have hle := hLe u v
    by_cases hcmp : f c1 ≤ f c2
    · refine ⟨c1, hs1, ?_⟩
      simp only [edgeWeightSum, List.length_cons, Nat.pow_succ]
      have h2' := Nat.le_trans (Nat.mul_le_mul_left _ hcmp) h2
      have hsum := Nat.add_le_add (Nat.mul_le_mul_left (R (φ u) (φ v)) h1)
                                  (Nat.mul_le_mul_left (D - R (φ u) (φ v)) h2')
      rw [← Nat.add_mul, Nat.add_sub_of_le hle] at hsum
      have heq : D ^ es.length * D * f c1 = D * (D ^ es.length * f c1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      rw [heq]; exact hsum
    · refine ⟨c2, hs2, ?_⟩
      simp only [edgeWeightSum, List.length_cons, Nat.pow_succ]
      have h1' := Nat.le_trans (Nat.mul_le_mul_left (D ^ es.length) (show f c2 ≤ f c1 by omega)) h1
      have hsum := Nat.add_le_add (Nat.mul_le_mul_left (R (φ u) (φ v)) h1')
                                  (Nat.mul_le_mul_left (D - R (φ u) (φ v)) h2)
      rw [← Nat.add_mul, Nat.add_sub_of_le hle] at hsum
      have heq : D ^ es.length * D * f c2 = D * (D ^ es.length * f c2) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      rw [heq]; exact hsum

/-- Valid edge list: every `(u, v) ∈ es` has `u < v` and no pair repeats. -/
def ValidEdges {N : Nat} : List (Fin N × Fin N) → Prop
  | [] => True
  | (u, v) :: es => u.val < v.val ∧ (u, v) ∉ es ∧ ValidEdges es

theorem edgeWeightSum_ignore_set {N : Nat} (R : Nat → Nat → Nat) (D : Nat) (φ : Fin N → Nat)
    (b : Bool) (sel : Fin N × Fin N → Bool) :
    ∀ (es : List (Fin N × Fin N)) (c0 : Fin N → Fin N → Bool),
      ValidEdges es → (∀ x y, R (φ x) (φ y) ≤ D) →
      edgeWeightSum R D φ (fun c => if es.all (fun e => !sel e || (c e.1 e.2 == b)) then 1 else 0) es c0 =
      es.foldr (fun e acc =>
        (if sel e then (if b then R (φ e.1) (φ e.2) else D - R (φ e.1) (φ e.2)) else D) * acc) 1 := by
  intro es
  induction es with
  | nil => intro c0 _ _; rfl
  | cons e es ih =>
    intro c0 ⟨huv, hnotmem, hval⟩ hLe
    rcases e with ⟨u, v⟩
    -- Note: inside `edgeWeightSum ... es (setEdge c0 u v b')`, the value at `(u, v)` is NEVER changed by `es`!
    have hfixed : ∀ (b' : Bool) (c1 : Fin N → Fin N → Bool), c1 u v = b' →
        edgeWeightSum R D φ (fun c => if ((u, v) :: es).all (fun e => !sel e || (c e.1 e.2 == b)) then 1 else 0) es c1 =
        (if !sel (u, v) || (b' == b) then 1 else 0) *
        edgeWeightSum R D φ (fun c => if es.all (fun e => !sel e || (c e.1 e.2 == b)) then 1 else 0) es c1 := by
      -- Prove more generally for any list `es2` not containing `(u, v)` with `ValidEdges es2`!
      intro b'
      have hgen : ∀ (es2 : List (Fin N × Fin N)), (u, v) ∉ es2 → ValidEdges es2 →
          ∀ (c1 : Fin N → Fin N → Bool), c1 u v = b' →
            edgeWeightSum R D φ (fun c => if ((!sel (u, v) || (c u v == b)) && es.all (fun e => !sel e || (c e.1 e.2 == b))) then 1 else 0) es2 c1 =
            (if !sel (u, v) || (b' == b) then 1 else 0) *
            edgeWeightSum R D φ (fun c => if es.all (fun e => !sel e || (c e.1 e.2 == b)) then 1 else 0) es2 c1 := by
        intro es2
        induction es2 with
        | nil =>
          intro _ _ c1 hc1
          simp only [edgeWeightSum, hc1]
          cases (!sel (u, v) || (b' == b)) <;> simp
        | cons e2 es2 ih2 =>
          rcases e2 with ⟨x, y⟩
          intro hnm2 ⟨huv2, _, hval2⟩ c1 hc1
          have hne1 : ¬(u = x ∧ v = y) := fun ⟨h1, h2⟩ => hnm2 (by subst h1; subst h2; exact List.mem_cons_self ..)
          have hne2 : ¬(u = y ∧ v = x) := fun ⟨h1, h2⟩ => by subst h1; subst h2; dsimp only at huv huv2; omega
          have hnm' : (u, v) ∉ es2 := fun hm => hnm2 (List.mem_cons_of_mem _ hm)
          simp only [edgeWeightSum]
          rw [ih2 hnm' hval2 (setEdge c1 x y true) (by rw [setEdge_other c1 x y u v true hne1 hne2, hc1]),
              ih2 hnm' hval2 (setEdge c1 x y false) (by rw [setEdge_other c1 x y u v false hne1 hne2, hc1])]
          rw [Nat.mul_add]
          have cL1 : R (φ x) (φ y) * ((if (!sel (u, v) || (b' == b)) = true then 1 else 0) * edgeWeightSum R D φ (fun c => if es.all (fun e => !sel e || (c e.1 e.2 == b)) = true then 1 else 0) es2 (setEdge c1 x y true)) =
                     (if (!sel (u, v) || (b' == b)) = true then 1 else 0) * (R (φ x) (φ y) * edgeWeightSum R D φ (fun c => if es.all (fun e => !sel e || (c e.1 e.2 == b)) = true then 1 else 0) es2 (setEdge c1 x y true)) := Nat.mul_left_comm ..
          have cL2 : (D - R (φ x) (φ y)) * ((if (!sel (u, v) || (b' == b)) = true then 1 else 0) * edgeWeightSum R D φ (fun c => if es.all (fun e => !sel e || (c e.1 e.2 == b)) = true then 1 else 0) es2 (setEdge c1 x y false)) =
                     (if (!sel (u, v) || (b' == b)) = true then 1 else 0) * ((D - R (φ x) (φ y)) * edgeWeightSum R D φ (fun c => if es.all (fun e => !sel e || (c e.1 e.2 == b)) = true then 1 else 0) es2 (setEdge c1 x y false)) := Nat.mul_left_comm ..
          rw [cL1, cL2]
      intro c1 hc1
      exact hgen es hnotmem hval c1 hc1
    simp only [edgeWeightSum, List.foldr_cons]
    rw [hfixed true (setEdge c0 u v true) (setEdge_same c0 u v true),
        hfixed false (setEdge c0 u v false) (setEdge_same c0 u v false),
        ih (setEdge c0 u v true) hval hLe,
        ih (setEdge c0 u v false) hval hLe]
    cases hsel : sel (u, v) <;> cases b <;> simp
    · rw [← Nat.add_mul, Nat.add_sub_of_le (hLe u v)]
    · rw [← Nat.add_mul, Nat.add_sub_of_le (hLe u v)]

/-- Build canonical strictly ordered pair list of all `(u, v)` with `u < v < N`. -/
def pairsBelow (N : Nat) : Nat → List (Fin N × Fin N)
  | 0 => []
  | u + 1 =>
    pairsBelow N u ++
      (List.range N).filterMap (fun v =>
        if h : u < v ∧ v < N then some (⟨u, by omega⟩, ⟨v, h.2⟩) else none)

def allPairs (N : Nat) : List (Fin N × Fin N) := pairsBelow N N

private theorem mem_pairsBelow_iff (N k : Nat) (u v : Fin N) :
    (u, v) ∈ pairsBelow N k ↔ u.val < k ∧ u.val < v.val := by
  induction k with
  | zero => simp [pairsBelow]
  | succ k ih =>
    simp only [pairsBelow, List.mem_append, List.mem_filterMap, List.mem_range, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨w, hw, hsome⟩)
      · exact ⟨by omega, h2⟩
      · split at hsome
        · rename_i hcond
          injection hsome with hp
          have hu : u.val = k := by have := congrArg (fun p : Fin N × Fin N => p.1.val) hp; simpa using this.symm
          have hv : v.val = w := by have := congrArg (fun p : Fin N × Fin N => p.2.val) hp; simpa using this.symm
          omega
        · cases hsome
    · rintro ⟨h1, h2⟩
      by_cases huk : u.val < k
      · exact Or.inl ⟨huk, h2⟩
      · right
        refine ⟨v.val, v.isLt, ?_⟩
        have heq : u.val = k := by omega
        have hcond : k < v.val ∧ v.val < N := ⟨by omega, v.isLt⟩
        simp only [dite_eq_left hcond]
        congr 1; apply Prod.ext <;> apply Fin.ext <;> simp [heq]

private theorem validEdges_append {N : Nat} {l1 l2 : List (Fin N × Fin N)}
    (h1 : ValidEdges l1) (h2 : ValidEdges l2) (hdisj : ∀ e, e ∈ l1 → e ∉ l2) :
    ValidEdges (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons e l1 ih =>
    rcases e with ⟨u, v⟩
    rcases h1 with ⟨huv, hnm, hv1⟩
    refine ⟨huv, ?_, ih hv1 (fun e' hm => hdisj e' (List.mem_cons_of_mem _ hm))⟩
    intro hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact hnm hm1
    · exact hdisj (u, v) (List.mem_cons_self ..) hm2

private theorem validEdges_pairsRow (N u : Nat) :
    ValidEdges ((List.range N).filterMap (fun v =>
      if h : u < v ∧ v < N then some (⟨u, by omega⟩, ⟨v, h.2⟩) else none)) := by
  have hgen : ∀ (l : List Nat), l.Nodup →
      ValidEdges (l.filterMap (fun v =>
        if h : u < v ∧ v < N then some (⟨u, by omega⟩, ⟨v, h.2⟩) else none)) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons w ws ih =>
      intro hnd
      have ⟨hwnm, hws⟩ := List.nodup_cons.mp hnd
      simp only [List.filterMap_cons]
      by_cases hcond : u < w ∧ w < N
      · simp only [dite_eq_left hcond]
        refine ⟨hcond.1, ?_, ih hws⟩
        simp only [List.mem_filterMap]
        rintro ⟨w', hw', hsome⟩
        split at hsome
        · injection hsome with hp
          have hw_eq : w' = w := by have := congrArg (fun p : Fin N × Fin N => p.2.val) hp; simpa using this
          exact hwnm (hw_eq ▸ hw')
        · cases hsome
      · simp only [dite_eq_right hcond]
        exact ih hws
  exact hgen (List.range N) List.nodup_range

theorem validEdges_allPairs (N : Nat) : ValidEdges (allPairs N) := by
  unfold allPairs
  have h : ∀ k, ValidEdges (pairsBelow N k) := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      apply validEdges_append ih (validEdges_pairsRow N k)
      intro ⟨u, v⟩ hm1 hm2
      have hu1 := (mem_pairsBelow_iff N k u v).mp hm1
      simp only [List.mem_filterMap] at hm2
      rcases hm2 with ⟨w, _, hsome⟩
      split at hsome
      · injection hsome with hp
        have hu2 : u.val = k := by have := congrArg (fun p : Fin N × Fin N => p.1.val) hp; simpa using this.symm
        omega
      · cases hsome
  exact h N

theorem mem_allPairs_iff (N : Nat) (u v : Fin N) :
    (u, v) ∈ allPairs N ↔ u.val < v.val := by
  unfold allPairs
  rw [mem_pairsBelow_iff]
  exact ⟨fun h => h.2, fun h => ⟨u.isLt, h⟩⟩

/-- Key zero-subtraction foldr identity: for any 10-element edge selector on `allPairs N` matching a 5-tuple T,
    `D^10 * foldr (if sel e then W e else D) = D^|es| * prod10 W`! -/
theorem foldr_sel_mul_pow {α : Type} (D : Nat) (sel : α → Bool) (W : α → Nat) :
    ∀ (es : List α),
      D ^ (es.filter sel).length * es.foldr (fun e acc => (if sel e then W e else D) * acc) 1 =
      D ^ es.length * (es.filter sel).foldr (fun e acc => W e * acc) 1 := by
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.filter_cons, List.foldr_cons, List.length_cons, Nat.pow_succ]
    cases h : sel e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : D ^ (List.filter sel es).length * (D * es.foldr (fun e acc => (if sel e = true then W e else D) * acc) 1) =
          D * (D ^ (List.filter sel es).length * es.foldr (fun e acc => (if sel e = true then W e else D) * acc) 1) := by
        rw [Nat.mul_left_comm]
      rw [h1, ih]
      have h2 : D ^ es.length * D * (List.filter sel es).foldr (fun e acc => W e * acc) 1 =
          D * (D ^ es.length * (List.filter sel es).foldr (fun e acc => W e * acc) 1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      exact h2.symm
    | true =>
      simp only [↓reduceIte, List.length_cons, List.foldr_cons, Nat.pow_succ]
      have h1 : D ^ (List.filter sel es).length * D * (W e * es.foldr (fun e acc => (if sel e = true then W e else D) * acc) 1) =
          (D * W e) * (D ^ (List.filter sel es).length * es.foldr (fun e acc => (if sel e = true then W e else D) * acc) 1) := by ac_rfl
      rw [h1, ih]
      ac_rfl

/-- Exact filter of `allPairs N` onto the 10 edges of a strictly increasing 5-tuple `i0 < i1 < i2 < i3 < i4`! -/
def sel5 {N : Nat} (i0 i1 i2 i3 i4 : Fin N) (e : Fin N × Fin N) : Bool :=
  (e.1 == i0 || e.1 == i1 || e.1 == i2 || e.1 == i3 || e.1 == i4) &&
  (e.2 == i0 || e.2 == i1 || e.2 == i2 || e.2 == i3 || e.2 == i4)

private theorem filter_range_singleton (N a : Nat) (ha : a < N) (p : Nat → Bool)
    (hp : ∀ x < N, p x = true ↔ x = a) :
    (List.range N).filter p = [a] := by
  have hgen : ∀ k, (∀ x < k, p x = true ↔ x = a) →
      (List.range k).filter p = if a < k then [a] else [] := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.filter_append, ih (fun x hx => hk x (Nat.lt_succ_of_lt hx))]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hka : k = a
      · subst hka
        have hpk : p k = true := (hk k (Nat.lt_succ_self k)).mpr rfl
        simp [hpk]
      · have hpk : p k = false := by
          cases h : p k
          · rfl
          · exact absurd ((hk k (Nat.lt_succ_self k)).mp h) hka
        simp only [hpk, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        by_cases hlt : a < k
        · have : a < k + 1 := by omega
          simp [hlt, this]
        · have : ¬(a < k + 1) := by omega
          simp [hlt, this]
  have hres := hgen N hp
  simp [ha] at hres
  exact hres

/-- Directly show the filtered 10 edges of `allPairs N` equal the exact 10-element list in order! -/
private theorem filter_allPairs_sel5 {N : Nat} (i0 i1 i2 i3 i4 : Fin N)
    (h01 : i0.val < i1.val) (h12 : i1.val < i2.val) (h23 : i2.val < i3.val) (h34 : i3.val < i4.val) :
    (allPairs N).filter (sel5 i0 i1 i2 i3 i4) =
    [(i0, i1), (i0, i2), (i0, i3), (i0, i4),
     (i1, i2), (i1, i3), (i1, i4),
     (i2, i3), (i2, i4), (i3, i4)] := by
  -- Helper for one row `u` of `pairsBelow`:
  have hrow : ∀ (u : Nat),
      ((List.range N).filterMap (fun v =>
        if h : u < v ∧ v < N then some (⟨u, by omega⟩, ⟨v, h.2⟩) else none)).filter (sel5 i0 i1 i2 i3 i4) =
      if u = i0.val then [(i0, i1), (i0, i2), (i0, i3), (i0, i4)]
      else if u = i1.val then [(i1, i2), (i1, i3), (i1, i4)]
      else if u = i2.val then [(i2, i3), (i2, i4)]
      else if u = i3.val then [(i3, i4)]
      else [] := by
    intro u
    -- Prove by induction on `k ≤ N` on `List.range k`!
    have hgen : ∀ k, k ≤ N →
        ((List.range k).filterMap (fun v =>
          if h : u < v ∧ v < N then some (⟨u, by omega⟩, ⟨v, h.2⟩) else none)).filter (sel5 i0 i1 i2 i3 i4) =
        if u = i0.val then
          (if i1.val < k then [(i0, i1)] else []) ++ (if i2.val < k then [(i0, i2)] else []) ++
          (if i3.val < k then [(i0, i3)] else []) ++ (if i4.val < k then [(i0, i4)] else [])
        else if u = i1.val then
          (if i2.val < k then [(i1, i2)] else []) ++ (if i3.val < k then [(i1, i3)] else []) ++
          (if i4.val < k then [(i1, i4)] else [])
        else if u = i2.val then
          (if i3.val < k then [(i2, i3)] else []) ++ (if i4.val < k then [(i2, i4)] else [])
        else if u = i3.val then
          (if i4.val < k then [(i3, i4)] else [])
        else [] := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.range_zero, List.filterMap_nil, List.filter_nil]
        split
        · simp
        · split
          · simp
          · split
            · simp
            · split <;> simp
      | succ k ih =>
        rw [List.range_succ, List.filterMap_append, List.filter_append, ih (by omega)]
        simp only [List.filterMap_cons, List.filterMap_nil]
        by_cases hcond : u < k ∧ k < N
        · simp only [dite_eq_left hcond, List.filter_cons, List.filter_nil]
          have hsel : sel5 i0 i1 i2 i3 i4 (⟨u, by omega⟩, ⟨k, hcond.2⟩) =
              ((u == i0.val || u == i1.val || u == i2.val || u == i3.val || u == i4.val) &&
               (k == i0.val || k == i1.val || k == i2.val || k == i3.val || k == i4.val)) := by
            have hbeq : ∀ (a b : Fin N), (a == b) = (a.val == b.val) := fun a b => by
              cases a; cases b; simp [BEq.beq]
            unfold sel5; simp only [hbeq]
          rw [hsel]
          by_cases hu0 : u = i0.val
          · subst hu0
            by_cases hk1 : k = i1.val
            · subst hk1; simp [show ¬(i2.val < i1.val) by omega, show ¬(i3.val < i1.val) by omega,
                show ¬(i4.val < i1.val) by omega, show ¬(i2.val < i1.val + 1) by omega,
                show ¬(i3.val < i1.val + 1) by omega, show ¬(i4.val < i1.val + 1) by omega]
            · by_cases hk2 : k = i2.val
              · subst hk2; simp [show i1.val < i2.val by omega, show i1.val < i2.val + 1 by omega,
                  show ¬(i3.val < i2.val) by omega, show ¬(i4.val < i2.val) by omega,
                  show ¬(i3.val < i2.val + 1) by omega, show ¬(i4.val < i2.val + 1) by omega]
              · by_cases hk3 : k = i3.val
                · subst hk3; simp [show i1.val < i3.val by omega, show i2.val < i3.val by omega,
                    show i1.val < i3.val + 1 by omega, show i2.val < i3.val + 1 by omega,
                    show ¬(i4.val < i3.val) by omega, show ¬(i4.val < i3.val + 1) by omega]
                · by_cases hk4 : k = i4.val
                  · subst hk4; simp [show i1.val < i4.val by omega, show i2.val < i4.val by omega,
                      show i3.val < i4.val by omega, show i1.val < i4.val + 1 by omega,
                      show i2.val < i4.val + 1 by omega, show i3.val < i4.val + 1 by omega]
                  · have hk0 : k ≠ i0.val := by omega
                    have hb : (k == i0.val || k == i1.val || k == i2.val || k == i3.val || k == i4.val) = false := by
                      simp [beq_false_of_ne hk0, beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3, beq_false_of_ne hk4]
                    have h1s : i1.val < k + 1 ↔ i1.val < k := by omega
                    have h2s : i2.val < k + 1 ↔ i2.val < k := by omega
                    have h3s : i3.val < k + 1 ↔ i3.val < k := by omega
                    have h4s : i4.val < k + 1 ↔ i4.val < k := by omega
                    simp [hb, h1s, h2s, h3s, h4s]
          · by_cases hu1 : u = i1.val
            · subst hu1
              by_cases hk2 : k = i2.val
              · subst hk2; simp [show ¬(i1.val = i0.val) by omega, show ¬(i3.val < i2.val) by omega,
                  show ¬(i4.val < i2.val) by omega, show ¬(i3.val < i2.val + 1) by omega, show ¬(i4.val < i2.val + 1) by omega]
              · by_cases hk3 : k = i3.val
                · subst hk3; simp [show ¬(i1.val = i0.val) by omega, show i2.val < i3.val by omega,
                    show i2.val < i3.val + 1 by omega, show ¬(i4.val < i3.val) by omega, show ¬(i4.val < i3.val + 1) by omega]
                · by_cases hk4 : k = i4.val
                  · subst hk4; simp [show ¬(i1.val = i0.val) by omega, show i2.val < i4.val by omega,
                      show i3.val < i4.val by omega, show i2.val < i4.val + 1 by omega, show i3.val < i4.val + 1 by omega]
                  · have hk0 : k ≠ i0.val := by omega
                    have hk1 : k ≠ i1.val := by omega
                    have hb : (k == i0.val || k == i1.val || k == i2.val || k == i3.val || k == i4.val) = false := by
                      simp [beq_false_of_ne hk0, beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3, beq_false_of_ne hk4]
                    have h2s : i2.val < k + 1 ↔ i2.val < k := by omega
                    have h3s : i3.val < k + 1 ↔ i3.val < k := by omega
                    have h4s : i4.val < k + 1 ↔ i4.val < k := by omega
                    simp [hu0, hb, h2s, h3s, h4s]
            · by_cases hu2 : u = i2.val
              · subst hu2
                by_cases hk3 : k = i3.val
                · subst hk3; simp [show ¬(i2.val = i0.val) by omega, show ¬(i2.val = i1.val) by omega,
                    show ¬(i4.val < i3.val) by omega, show ¬(i4.val < i3.val + 1) by omega]
                · by_cases hk4 : k = i4.val
                  · subst hk4; simp [show ¬(i2.val = i0.val) by omega, show ¬(i2.val = i1.val) by omega,
                      show i3.val < i4.val by omega, show i3.val < i4.val + 1 by omega]
                  · have hk0 : k ≠ i0.val := by omega
                    have hk1 : k ≠ i1.val := by omega
                    have hk2 : k ≠ i2.val := by omega
                    have hb : (k == i0.val || k == i1.val || k == i2.val || k == i3.val || k == i4.val) = false := by
                      simp [beq_false_of_ne hk0, beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3, beq_false_of_ne hk4]
                    have h3s : i3.val < k + 1 ↔ i3.val < k := by omega
                    have h4s : i4.val < k + 1 ↔ i4.val < k := by omega
                    simp [hu0, hu1, hb, h3s, h4s]
              · by_cases hu3 : u = i3.val
                · subst hu3
                  by_cases hk4 : k = i4.val
                  · subst hk4; simp [show ¬(i3.val = i0.val) by omega, show ¬(i3.val = i1.val) by omega,
                      show ¬(i3.val = i2.val) by omega]
                  · have hk0 : k ≠ i0.val := by omega
                    have hk1 : k ≠ i1.val := by omega
                    have hk2 : k ≠ i2.val := by omega
                    have hk3 : k ≠ i3.val := by omega
                    have hb : (k == i0.val || k == i1.val || k == i2.val || k == i3.val || k == i4.val) = false := by
                      simp [beq_false_of_ne hk0, beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3, beq_false_of_ne hk4]
                    have h4s : i4.val < k + 1 ↔ i4.val < k := by omega
                    simp [hu0, hu1, hu2, hb, h4s]
                · by_cases hu4 : u = i4.val
                  · subst hu4
                    have hk0 : k ≠ i0.val := by omega
                    have hk1 : k ≠ i1.val := by omega
                    have hk2 : k ≠ i2.val := by omega
                    have hk3 : k ≠ i3.val := by omega
                    have hk4 : k ≠ i4.val := by omega
                    have hb : (k == i0.val || k == i1.val || k == i2.val || k == i3.val || k == i4.val) = false := by
                      simp [beq_false_of_ne hk0, beq_false_of_ne hk1, beq_false_of_ne hk2, beq_false_of_ne hk3, beq_false_of_ne hk4]
                    simp [hu0, hu1, hu2, hu3, hb]
                  · have hb : (u == i0.val || u == i1.val || u == i2.val || u == i3.val || u == i4.val) = false := by
                      simp [beq_false_of_ne hu0, beq_false_of_ne hu1, beq_false_of_ne hu2, beq_false_of_ne hu3, beq_false_of_ne hu4]
                    simp [hu0, hu1, hu2, hu3, hb]
        · simp only [dite_eq_right hcond, List.filter_nil, List.append_nil]
          have hge : k ≤ u := by omega
          by_cases hu0 : u = i0.val
          · subst hu0; simp [show ¬(i1.val < k) by omega, show ¬(i2.val < k) by omega,
              show ¬(i3.val < k) by omega, show ¬(i4.val < k) by omega,
              show ¬(i1.val < k + 1) by omega, show ¬(i2.val < k + 1) by omega,
              show ¬(i3.val < k + 1) by omega, show ¬(i4.val < k + 1) by omega]
          · by_cases hu1 : u = i1.val
            · subst hu1; simp [hu0, show ¬(i2.val < k) by omega, show ¬(i3.val < k) by omega,
                show ¬(i4.val < k) by omega, show ¬(i2.val < k + 1) by omega,
                show ¬(i3.val < k + 1) by omega, show ¬(i4.val < k + 1) by omega]
            · by_cases hu2 : u = i2.val
              · subst hu2; simp [hu0, hu1, show ¬(i3.val < k) by omega, show ¬(i4.val < k) by omega,
                  show ¬(i3.val < k + 1) by omega, show ¬(i4.val < k + 1) by omega]
              · by_cases hu3 : u = i3.val
                · subst hu3; simp [hu0, hu1, hu2, show ¬(i4.val < k) by omega, show ¬(i4.val < k + 1) by omega]
                · simp [hu0, hu1, hu2, hu3]
    have hN := hgen N (Nat.le_refl N)
    simp only [i1.isLt, i2.isLt, i3.isLt, i4.isLt, ↓reduceIte, List.cons_append, List.nil_append] at hN
    exact hN
  -- Now fold across `pairsBelow N k` for `k = N`!
  unfold allPairs
  have hpb : ∀ k,
      (pairsBelow N k).filter (sel5 i0 i1 i2 i3 i4) =
      (if i0.val < k then [(i0, i1), (i0, i2), (i0, i3), (i0, i4)] else []) ++
      (if i1.val < k then [(i1, i2), (i1, i3), (i1, i4)] else []) ++
      (if i2.val < k then [(i2, i3), (i2, i4)] else []) ++
      (if i3.val < k then [(i3, i4)] else []) := by
    intro k
    induction k with
    | zero => simp [pairsBelow]
    | succ k ih =>
      simp only [pairsBelow, List.filter_append, ih, hrow k]
      by_cases hk0 : k = i0.val
      · subst hk0; simp [show ¬(i1.val < i0.val) by omega, show ¬(i2.val < i0.val) by omega,
          show ¬(i3.val < i0.val) by omega, show ¬(i1.val < i0.val + 1) by omega,
          show ¬(i2.val < i0.val + 1) by omega, show ¬(i3.val < i0.val + 1) by omega]
      · by_cases hk1 : k = i1.val
        · subst hk1; simp [show ¬(i1.val = i0.val) by omega, show i0.val < i1.val by omega,
            show i0.val < i1.val + 1 by omega, show ¬(i2.val < i1.val) by omega,
            show ¬(i3.val < i1.val) by omega, show ¬(i2.val < i1.val + 1) by omega, show ¬(i3.val < i1.val + 1) by omega]
        · by_cases hk2 : k = i2.val
          · subst hk2; simp [show ¬(i2.val = i0.val) by omega, show ¬(i2.val = i1.val) by omega,
              show i0.val < i2.val by omega, show i1.val < i2.val by omega,
              show i0.val < i2.val + 1 by omega, show i1.val < i2.val + 1 by omega,
              show ¬(i3.val < i2.val) by omega, show ¬(i3.val < i2.val + 1) by omega]
          · by_cases hk3 : k = i3.val
            · subst hk3; simp [show ¬(i3.val = i0.val) by omega, show ¬(i3.val = i1.val) by omega,
                show ¬(i3.val = i2.val) by omega, show i0.val < i3.val by omega, show i1.val < i3.val by omega,
                show i2.val < i3.val by omega, show i0.val < i3.val + 1 by omega,
                show i1.val < i3.val + 1 by omega, show i2.val < i3.val + 1 by omega]
            · have h0s : i0.val < k + 1 ↔ i0.val < k := by omega
              have h1s : i1.val < k + 1 ↔ i1.val < k := by omega
              have h2s : i2.val < k + 1 ↔ i2.val < k := by omega
              have h3s : i3.val < k + 1 ↔ i3.val < k := by omega
              simp [hk0, hk1, hk2, hk3, h0s, h1s, h2s, h3s]
  have hres := hpb N
  simp only [i0.isLt, i1.isLt, i2.isLt, i3.isLt, ↓reduceIte, List.cons_append, List.nil_append] at hres
  exact hres

theorem all_sel5_eq_isAllColorK5 {N : Nat} (b : Bool) (c : Fin N → Fin N → Bool)
    (i0 i1 i2 i3 i4 : Fin N)
    (h01 : i0.val < i1.val) (h12 : i1.val < i2.val) (h23 : i2.val < i3.val) (h34 : i3.val < i4.val) :
    (allPairs N).all (fun e => !sel5 i0 i1 i2 i3 i4 e || (c e.1 e.2 == b)) =
    isAllColorK5 b c i0 i1 i2 i3 i4 := by
  have hall : ∀ (l : List (Fin N × Fin N)),
      l.all (fun e => !sel5 i0 i1 i2 i3 i4 e || (c e.1 e.2 == b)) =
      (l.filter (sel5 i0 i1 i2 i3 i4)).all (fun e => c e.1 e.2 == b) := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.all_cons, List.filter_cons]
      cases h : sel5 i0 i1 i2 i3 i4 e with
      | false => simp only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte, ih]
      | true => simp only [Bool.not_true, Bool.false_or, ↓reduceIte, List.all_cons, ih]
  rw [hall, filter_allPairs_sel5 i0 i1 i2 i3 i4 h01 h12 h23 h34]
  simp [isAllColorK5, Bool.and_assoc]

/-- Weighted sum over all vertex-part assignments φ : Fin k → Nat (each vertex in 0..M-1). -/
def vertSum (M : Nat) : (k : Nat) → ((Fin k → Nat) → Nat) → Nat
  | 0, F => F (fun i => Fin.elim0 i)
  | k + 1, F =>
    finSum M (fun v =>
      vertSum M k (fun φ => F (fun i => if h : i.val < k then φ ⟨i.val, h⟩ else v)))

theorem vertSum_add (M k : Nat) (F G : (Fin k → Nat) → Nat) :
    vertSum M k (fun φ => F φ + G φ) = vertSum M k F + vertSum M k G := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [vertSum, ih, finSum_add]

theorem vertSum_mul_left (M k c : Nat) (F : (Fin k → Nat) → Nat) :
    vertSum M k (fun φ => c * F φ) = c * vertSum M k F := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [vertSum, ih, finSum_mul_left]

theorem vertSum_zero (M k : Nat) : vertSum M k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [vertSum]; rw [show (fun v => vertSum M k (fun _ => 0)) = (fun _ => 0) from funext (fun _ => ih)]; exact finSum_zero M

theorem vertSum_finSum (M k n : Nat) (F : Nat → (Fin k → Nat) → Nat) :
    vertSum M k (fun φ => finSum n (fun i => F i φ)) = finSum n (fun i => vertSum M k (F i)) := by
  induction n with
  | zero => exact vertSum_zero M k
  | succ n ih => simp only [finSum, vertSum_add, ih]

theorem vertSum_exists (M k : Nat) (hM : 0 < M) (F : (Fin k → Nat) → Nat) :
    ∃ φ : Fin k → Nat, (∀ i, φ i < M) ∧ M ^ k * F φ ≤ vertSum M k F := by
  induction k with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [vertSum]⟩
  | succ k ih =>
    -- Pick v < M minimizing vertSum M k (...)!
    have hmin : ∀ m, 0 < m → ∀ (g : Nat → Nat), ∃ v, v < m ∧ m * g v ≤ finSum m g := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro _ g
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨0, Nat.zero_lt_one, by simp [finSum]⟩
        · have ⟨v, hv, hle⟩ := ihm (by omega) g
          by_cases hcmp : g v ≤ g m
          · refine ⟨v, Nat.lt_succ_of_lt hv, ?_⟩
            simp only [finSum, Nat.succ_mul]; omega
          · refine ⟨m, Nat.lt_succ_self m, ?_⟩
            simp only [finSum, Nat.succ_mul]
            have h1 : m * g m ≤ m * g v := Nat.mul_le_mul_left m (by omega)
            omega
    let G : Nat → Nat := fun v => vertSum M k (fun φ => F (fun i => if h : i.val < k then φ ⟨i.val, h⟩ else v))
    have ⟨v, hv, hvg⟩ := hmin M hM G
    have ⟨φ, hφ, hφle⟩ := ih (fun φ => F (fun i => if h : i.val < k then φ ⟨i.val, h⟩ else v))
    refine ⟨fun i => if h : i.val < k then φ ⟨i.val, h⟩ else v, ?_, ?_⟩
    · intro i; dsimp only; split; exact hφ _; exact hv
    · simp only [vertSum, Nat.pow_succ]
      have h1 : M ^ k * M * F (fun i => if h : i.val < k then φ ⟨i.val, h⟩ else v) =
          M * (M ^ k * F (fun i => if h : i.val < k then φ ⟨i.val, h⟩ else v)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      rw [h1]
      exact Nat.le_trans (Nat.mul_le_mul_left M hφle) hvg

/-- Evaluation of `vertSum M N` on a function depending ONLY on 5 fixed indices `i0 < i1 < i2 < i3 < i4 < N`! -/
theorem vertSum_eval4 (M : Nat) (g : Nat → Nat → Nat → Nat → Nat) :
    ∀ (N : Nat) (i0 i1 i2 i3 : Fin N),
      i0.val < i1.val → i1.val < i2.val → i2.val < i3.val →
      M ^ 4 * vertSum M N (fun φ => g (φ i0) (φ i1) (φ i2) (φ i3)) =
      M ^ N * finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 =>
        finSum M (fun x3 => g x0 x1 x2 x3)))) := by
  have h1 : ∀ (N : Nat) (i0 : Fin N) (f : Nat → Nat),
      M * vertSum M N (fun φ => f (φ i0)) = M ^ N * finSum M f := by
    intro N
    induction N with
    | zero => intro i0; exact Fin.elim0 i0
    | succ k ih =>
      intro i0 f
      simp only [vertSum, Nat.pow_succ]
      by_cases hlt : i0.val < k
      · have heq : ∀ v, vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)) =
            vertSum M k (fun φ => f (φ ⟨i0.val, hlt⟩)) := fun v => by simp [hlt]
        simp only [heq, finSum_const]
        have hstep := ih ⟨i0.val, hlt⟩ f
        have h1a : M * (M * vertSum M k (fun φ => f (φ ⟨i0.val, hlt⟩))) =
            M * (M ^ k * finSum M f) := congrArg (M * ·) hstep
        rw [h1a, Nat.mul_assoc, Nat.mul_left_comm]
      · have heq : ∀ v, vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)) =
            M ^ k * f v := by
          intro v; simp only [dite_eq_right hlt]
          clear hlt ih i0
          induction k with
          | zero => simp [vertSum]
          | succ j ihj => simp only [vertSum, ihj, finSum_const, Nat.pow_succ]; rw [Nat.mul_assoc, Nat.mul_left_comm]
        simp only [heq, finSum_mul_left]
        rw [Nat.mul_assoc, Nat.mul_left_comm]
  have h2 : ∀ (N : Nat) (i0 i1 : Fin N), i0.val < i1.val → ∀ (f : Nat → Nat → Nat),
      M ^ 2 * vertSum M N (fun φ => f (φ i0) (φ i1)) = M ^ N * finSum M (fun x0 => finSum M (fun x1 => f x0 x1)) := by
    intro N
    induction N with
    | zero => intro i0; exact Fin.elim0 i0
    | succ k ih =>
      intro i0 i1 h01 f
      simp only [vertSum]
      rw [Nat.pow_succ M k]
      by_cases h1lt : i1.val < k
      · have h0lt : i0.val < k := by omega
        have heq : ∀ v, vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v) (if h : i1.val < k then φ ⟨i1.val, h⟩ else v)) =
            vertSum M k (fun φ => f (φ ⟨i0.val, h0lt⟩) (φ ⟨i1.val, h1lt⟩)) := fun v => by simp [h0lt, h1lt]
        simp only [heq, finSum_const]
        have hstep := ih ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩ h01 f
        rw [Nat.mul_left_comm, hstep]; ac_rfl
      · have h0lt : i0.val < k := by omega
        have heq : ∀ v, M * vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v) (if h : i1.val < k then φ ⟨i1.val, h⟩ else v)) =
            M ^ k * finSum M (fun x0 => f x0 v) := by
          intro v; simp only [dite_eq_left h0lt, dite_eq_right h1lt]
          exact h1 k ⟨i0.val, h0lt⟩ (fun x0 => f x0 v)
        have hpow : M ^ 2 = M * M := by simp [Nat.pow_succ]
        rw [hpow, Nat.mul_assoc, ← finSum_mul_left]
        simp only [heq, finSum_mul_left]
        rw [finSum_swap M M]; ac_rfl
  have h3 : ∀ (N : Nat) (i0 i1 i2 : Fin N), i0.val < i1.val → i1.val < i2.val → ∀ (f : Nat → Nat → Nat → Nat),
      M ^ 3 * vertSum M N (fun φ => f (φ i0) (φ i1) (φ i2)) =
      M ^ N * finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => f x0 x1 x2))) := by
    intro N
    induction N with
    | zero => intro i0; exact Fin.elim0 i0
    | succ k ih =>
      intro i0 i1 i2 h01 h12 f
      simp only [vertSum]
      rw [Nat.pow_succ M k]
      by_cases h2lt : i2.val < k
      · have h0lt : i0.val < k := by omega
        have h1lt : i1.val < k := by omega
        have heq : ∀ v, vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)
            (if h : i1.val < k then φ ⟨i1.val, h⟩ else v) (if h : i2.val < k then φ ⟨i2.val, h⟩ else v)) =
            vertSum M k (fun φ => f (φ ⟨i0.val, h0lt⟩) (φ ⟨i1.val, h1lt⟩) (φ ⟨i2.val, h2lt⟩)) :=
          fun v => by simp [h0lt, h1lt, h2lt]
        simp only [heq, finSum_const]
        rw [Nat.mul_left_comm, ih ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩ ⟨i2.val, h2lt⟩ h01 h12 f]; ac_rfl
      · have h0lt : i0.val < k := by omega
        have h1lt : i1.val < k := by omega
        have heq : ∀ v, M ^ 2 * vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)
            (if h : i1.val < k then φ ⟨i1.val, h⟩ else v) (if h : i2.val < k then φ ⟨i2.val, h⟩ else v)) =
            M ^ k * finSum M (fun x0 => finSum M (fun x1 => f x0 x1 v)) := by
          intro v; simp only [dite_eq_left h0lt, dite_eq_left h1lt, dite_eq_right h2lt]
          exact h2 k ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩ h01 (fun x0 x1 => f x0 x1 v)
        have hpow : M ^ 3 = M * M ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.mul_assoc, ← finSum_mul_left]
        simp only [heq, finSum_mul_left]
        have hsw : finSum M (fun v => finSum M (fun x0 => finSum M (fun x1 => f x0 x1 v))) =
            finSum M (fun x0 => finSum M (fun x1 => finSum M (fun v => f x0 x1 v))) := by
          rw [finSum_swap M M]
          apply finSum_congr; intro x0 _; exact finSum_swap M M _
        rw [hsw]; ac_rfl
  have h4 : ∀ (N : Nat) (i0 i1 i2 i3 : Fin N), i0.val < i1.val → i1.val < i2.val → i2.val < i3.val →
      ∀ (f : Nat → Nat → Nat → Nat → Nat),
      M ^ 4 * vertSum M N (fun φ => f (φ i0) (φ i1) (φ i2) (φ i3)) =
      M ^ N * finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => finSum M (fun x3 => f x0 x1 x2 x3)))) := by
    intro N
    induction N with
    | zero => intro i0; exact Fin.elim0 i0
    | succ k ih =>
      intro i0 i1 i2 i3 h01 h12 h23 f
      simp only [vertSum]
      rw [Nat.pow_succ M k]
      by_cases h3lt : i3.val < k
      · have h0lt : i0.val < k := by omega
        have h1lt : i1.val < k := by omega
        have h2lt : i2.val < k := by omega
        have heq : ∀ v, vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)
            (if h : i1.val < k then φ ⟨i1.val, h⟩ else v) (if h : i2.val < k then φ ⟨i2.val, h⟩ else v)
            (if h : i3.val < k then φ ⟨i3.val, h⟩ else v)) =
            vertSum M k (fun φ => f (φ ⟨i0.val, h0lt⟩) (φ ⟨i1.val, h1lt⟩) (φ ⟨i2.val, h2lt⟩) (φ ⟨i3.val, h3lt⟩)) :=
          fun v => by simp [h0lt, h1lt, h2lt, h3lt]
        simp only [heq, finSum_const]
        rw [Nat.mul_left_comm, ih ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩ ⟨i2.val, h2lt⟩ ⟨i3.val, h3lt⟩ h01 h12 h23 f]; ac_rfl
      · have h0lt : i0.val < k := by omega
        have h1lt : i1.val < k := by omega
        have h2lt : i2.val < k := by omega
        have heq : ∀ v, M ^ 3 * vertSum M k (fun φ => f (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)
            (if h : i1.val < k then φ ⟨i1.val, h⟩ else v) (if h : i2.val < k then φ ⟨i2.val, h⟩ else v)
            (if h : i3.val < k then φ ⟨i3.val, h⟩ else v)) =
            M ^ k * finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => f x0 x1 x2 v))) := by
          intro v; simp only [dite_eq_left h0lt, dite_eq_left h1lt, dite_eq_left h2lt, dite_eq_right h3lt]
          exact h3 k ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩ ⟨i2.val, h2lt⟩ h01 h12 (fun x0 x1 x2 => f x0 x1 x2 v)
        have hpow : M ^ 4 = M * M ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.mul_assoc, ← finSum_mul_left]
        simp only [heq, finSum_mul_left]
        have hsw : finSum M (fun v => finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => f x0 x1 x2 v)))) =
            finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => finSum M (fun v => f x0 x1 x2 v)))) := by
          rw [finSum_swap M M]; apply finSum_congr; intro x0 _
          rw [finSum_swap M M]; apply finSum_congr; intro x1 _
          exact finSum_swap M M _
        rw [hsw]; ac_rfl
  exact fun n a b c d h1 h2 h3 => h4 n a b c d h1 h2 h3 g

private theorem vertSum_eval5 (M : Nat) (g : Nat → Nat → Nat → Nat → Nat → Nat) :
    ∀ (N : Nat) (i0 i1 i2 i3 i4 : Fin N),
      i0.val < i1.val → i1.val < i2.val → i2.val < i3.val → i3.val < i4.val →
      M ^ 5 * vertSum M N (fun φ => g (φ i0) (φ i1) (φ i2) (φ i3) (φ i4)) =
      M ^ N * finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 =>
        finSum M (fun x3 => finSum M (fun x4 => g x0 x1 x2 x3 x4))))) := by
  -- Prove a 1-shot general lemma for k = 0..5 free slots!

  intro N
  induction N with
  | zero => intro i0; exact Fin.elim0 i0
  | succ k ih =>
    intro i0 i1 i2 i3 i4 h01 h12 h23 h34
    simp only [vertSum]
    rw [Nat.pow_succ M k]
    by_cases h4lt : i4.val < k
    · have h0lt : i0.val < k := by omega
      have h1lt : i1.val < k := by omega
      have h2lt : i2.val < k := by omega
      have h3lt : i3.val < k := by omega
      have heq : ∀ v, vertSum M k (fun φ => g (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)
          (if h : i1.val < k then φ ⟨i1.val, h⟩ else v) (if h : i2.val < k then φ ⟨i2.val, h⟩ else v)
          (if h : i3.val < k then φ ⟨i3.val, h⟩ else v) (if h : i4.val < k then φ ⟨i4.val, h⟩ else v)) =
          vertSum M k (fun φ => g (φ ⟨i0.val, h0lt⟩) (φ ⟨i1.val, h1lt⟩) (φ ⟨i2.val, h2lt⟩) (φ ⟨i3.val, h3lt⟩) (φ ⟨i4.val, h4lt⟩)) :=
        fun v => by simp [h0lt, h1lt, h2lt, h3lt, h4lt]
      simp only [heq, finSum_const]
      rw [Nat.mul_left_comm, ih ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩ ⟨i2.val, h2lt⟩ ⟨i3.val, h3lt⟩ ⟨i4.val, h4lt⟩ h01 h12 h23 h34]; ac_rfl
    · have h0lt : i0.val < k := by omega
      have h1lt : i1.val < k := by omega
      have h2lt : i2.val < k := by omega
      have h3lt : i3.val < k := by omega
      have heq : ∀ v, M ^ 4 * vertSum M k (fun φ => g (if h : i0.val < k then φ ⟨i0.val, h⟩ else v)
          (if h : i1.val < k then φ ⟨i1.val, h⟩ else v) (if h : i2.val < k then φ ⟨i2.val, h⟩ else v)
          (if h : i3.val < k then φ ⟨i3.val, h⟩ else v) (if h : i4.val < k then φ ⟨i4.val, h⟩ else v)) =
          M ^ k * finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => finSum M (fun x3 => g x0 x1 x2 x3 v)))) := by
        intro v; simp only [dite_eq_left h0lt, dite_eq_left h1lt, dite_eq_left h2lt, dite_eq_left h3lt, dite_eq_right h4lt]
        exact vertSum_eval4 M (fun x0 x1 x2 x3 => g x0 x1 x2 x3 v) k ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩ ⟨i2.val, h2lt⟩ ⟨i3.val, h3lt⟩ h01 h12 h23
      have hpow : M ^ 5 = M * M ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc, ← finSum_mul_left]
      simp only [heq, finSum_mul_left]
      have hsw : finSum M (fun v => finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => finSum M (fun x3 => g x0 x1 x2 x3 v))))) =
          finSum M (fun x0 => finSum M (fun x1 => finSum M (fun x2 => finSum M (fun x3 => finSum M (fun v => g x0 x1 x2 x3 v))))) := by
        rw [finSum_swap M M]; apply finSum_congr; intro x0 _
        rw [finSum_swap M M]; apply finSum_congr; intro x1 _
        rw [finSum_swap M M]; apply finSum_congr; intro x2 _
        exact finSum_swap M M _
      rw [hsw]; ac_rfl

/-- MASTER PROBABILISTIC BLOW-UP EXISTENCE THEOREM (∀ N ≥ 5, 100% Pure Nat Init, ZERO Measure Theory!):
    For any M > 0, D > 0, symmetric R ≤ D, and ANY N ≥ 5, there exists a symmetric 2-coloring c of K_N
    whose monochromatic K_5 count satisfies:
      D^10 * M^5 * monoK5Count N c ≤ choose5 N * (homK5 M R + homK5 M (fun x y => D - R x y))! -/
theorem exists_coloring_le_graphon (M D : Nat) (hM : 0 < M) (hD : 0 < D)
    (R : Nat → Nat → Nat) (hLe : ∀ x < M, ∀ y < M, R x y ≤ D) (N : Nat) :
    ∃ c : Fin N → Fin N → Bool,
      (∀ i j, c i j = c j i) ∧
      D ^ 10 * M ^ 5 * monoK5Count N c ≤
      choose5 N * (homK5 M R + homK5 M (fun x y => D - R x y)) := by
  let es := allPairs N
  let c0 : Fin N → Fin N → Bool := fun _ _ => false
  have hc0 : ∀ x y, c0 x y = c0 y x := fun _ _ => rfl
  -- Step 1: Compute exact edgeWeightSum for ANY valid φ (∀ i, φ i < M):
  have hedge : ∀ (φ : Fin N → Nat), (∀ i, φ i < M) →
      D ^ 10 * edgeWeightSum R D φ (monoK5Count N) es c0 =
      D ^ es.length *
        finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => finSum N (fun i4 =>
          if h : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < N then
            prod10 R (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩) (φ ⟨i4, by omega⟩) +
            prod10 (fun x y => D - R x y) (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩) (φ ⟨i4, by omega⟩)
          else 0))))) := by
    intro φ hφ
    have hLeφ : ∀ x y : Fin N, R (φ x) (φ y) ≤ D := fun x y => hLe _ (hφ x) _ (hφ y)
    unfold monoK5Count count5Tuples
    simp only [edgeWeightSum_finSum, ← finSum_mul_left]
    apply finSum_congr; intro i0 _; apply finSum_congr; intro i1 _
    apply finSum_congr; intro i2 _; apply finSum_congr; intro i3 _
    apply finSum_congr; intro i4 _
    split
    · rename_i h
      let j0 : Fin N := ⟨i0, by omega⟩
      let j1 : Fin N := ⟨i1, by omega⟩
      let j2 : Fin N := ⟨i2, by omega⟩
      let j3 : Fin N := ⟨i3, by omega⟩
      let j4 : Fin N := ⟨i4, by omega⟩
      rw [edgeWeightSum_congr R D φ _ _ (fun c => isMonoK5_add c j0 j1 j2 j3 j4) es c0,
          edgeWeightSum_add, Nat.mul_add]
      have hT : ∀ (b : Bool),
          D ^ 10 * edgeWeightSum R D φ (fun c => if isAllColorK5 b c j0 j1 j2 j3 j4 then 1 else 0) es c0 =
          D ^ es.length * prod10 (if b then R else fun x y => D - R x y) (φ j0) (φ j1) (φ j2) (φ j3) (φ j4) := by
        intro b
        rw [edgeWeightSum_congr R D φ _ _ (fun c => by
          rw [← all_sel5_eq_isAllColorK5 b c j0 j1 j2 j3 j4 h.1 h.2.1 h.2.2.1 h.2.2.2.1]) es c0]
        rw [edgeWeightSum_ignore_set R D φ b (sel5 j0 j1 j2 j3 j4) es c0 (validEdges_allPairs N) hLeφ]
        have hflt := filter_allPairs_sel5 j0 j1 j2 j3 j4 h.1 h.2.1 h.2.2.1 h.2.2.2.1
        have hlen : (es.filter (sel5 j0 j1 j2 j3 j4)).length = 10 := by
          dsimp only [es]; rw [hflt]; rfl
        rw [← hlen]
        have hfm := foldr_sel_mul_pow D (sel5 j0 j1 j2 j3 j4)
          (fun e => if b then R (φ e.1) (φ e.2) else D - R (φ e.1) (φ e.2)) es
        rw [hfm]
        congr 1
        dsimp only [es]; rw [hflt]
        cases b <;> simp [prod10, Nat.mul_assoc]
      rw [hT true, hT false, ← Nat.mul_add]
      rfl
    · have hz : ∀ (l : List (Fin N × Fin N)) (c' : Fin N → Fin N → Bool),
          edgeWeightSum R D φ (fun _ => 0) l c' = 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons e l ih => rcases e with ⟨u, v⟩; intro c'; simp [edgeWeightSum, ih]
      simp [hz es c0]
  -- Step 2: Apply pigeonhole over φ : Fin N → Nat (vertSum M N)!
  have hver_congr : ∀ (k : Nat) (F G : (Fin k → Nat) → Nat),
      (∀ φ, (∀ i, φ i < M) → F φ = G φ) → vertSum M k F = vertSum M k G := by
    intro k
    induction k with
    | zero => intro F G h; exact h _ (fun i => Fin.elim0 i)
    | succ k ih =>
      intro F G h
      simp only [vertSum]
      apply finSum_congr; intro v hv
      apply ih; intro φ hφ
      apply h; intro i; split; exact hφ _; exact hv
  let F_main : (Fin N → Nat) → Nat := fun φ => edgeWeightSum R D φ (monoK5Count N) es c0
  have htot : M ^ 5 * (D ^ 10 * vertSum M N F_main) =
      M ^ N * (D ^ es.length * (choose5 N * (homK5 M R + homK5 M (fun x y => D - R x y)))) := by
    rw [← vertSum_mul_left]
    rw [hver_congr N (fun φ => D ^ 10 * F_main φ) _ hedge]
    rw [vertSum_mul_left, Nat.mul_left_comm (M ^ 5) (D ^ es.length)]
    have hinner : M ^ 5 * vertSum M N (fun φ =>
        finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => finSum N (fun i4 =>
          if h : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < N then
            prod10 R (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩) (φ ⟨i4, by omega⟩) +
            prod10 (fun x y => D - R x y) (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩) (φ ⟨i4, by omega⟩)
          else 0)))))) =
      M ^ N * (choose5 N * (homK5 M R + homK5 M (fun x y => D - R x y))) := by
      simp only [vertSum_finSum, ← finSum_mul_left]
      unfold choose5 count5Tuples
      simp only [← finSum_mul_right, ← finSum_mul_left]
      apply finSum_congr; intro i0 _; apply finSum_congr; intro i1 _
      apply finSum_congr; intro i2 _; apply finSum_congr; intro i3 _
      apply finSum_congr; intro i4 _
      split
      · rename_i h
        rw [vertSum_add, Nat.mul_add]
        have hr := vertSum_eval5 M (prod10 R) N ⟨i0, by omega⟩ ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i3, by omega⟩ ⟨i4, by omega⟩ h.1 h.2.1 h.2.2.1 h.2.2.2.1
        have hb := vertSum_eval5 M (prod10 (fun x y => D - R x y)) N ⟨i0, by omega⟩ ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i3, by omega⟩ ⟨i4, by omega⟩ h.1 h.2.1 h.2.2.1 h.2.2.2.1
        rw [hr, hb]; unfold homK5; simp [Nat.mul_add]
      · simp [vertSum_zero]
    rw [hinner, Nat.mul_left_comm]
  -- Step 3: Pigeonhole on φ, then pigeonhole on c!
  have ⟨φ, hφ_lt, hφ_le⟩ := vertSum_exists M N hM F_main
  have hLeφ : ∀ x y : Fin N, R (φ x) (φ y) ≤ D := fun x y => hLe _ (hφ_lt x) _ (hφ_lt y)
  have ⟨c, hcsym, hcle⟩ := edgeWeightSum_exists R D φ hLeφ (monoK5Count N) es c0 hc0
  refine ⟨c, hcsym, ?_⟩
  have h1 : M ^ N * (D ^ es.length * (D ^ 10 * M ^ 5 * monoK5Count N c)) ≤
      M ^ N * (D ^ es.length * (choose5 N * (homK5 M R + homK5 M (fun x y => D - R x y)))) := by
    have hstep1 : D ^ 10 * M ^ 5 * (D ^ es.length * monoK5Count N c) ≤
        D ^ 10 * M ^ 5 * F_main φ := Nat.mul_le_mul_left _ hcle
    have hstep2 : M ^ N * (D ^ 10 * M ^ 5 * (D ^ es.length * monoK5Count N c)) ≤
        M ^ N * (D ^ 10 * M ^ 5 * F_main φ) := Nat.mul_le_mul_left _ hstep1
    have hstep3 : M ^ N * (D ^ 10 * M ^ 5 * F_main φ) =
        M ^ 5 * (D ^ 10 * (M ^ N * F_main φ)) := by ac_rfl
    have hstep4 : M ^ 5 * (D ^ 10 * (M ^ N * F_main φ)) ≤
        M ^ 5 * (D ^ 10 * vertSum M N F_main) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hφ_le)
    have hL : M ^ N * (D ^ es.length * (D ^ 10 * M ^ 5 * monoK5Count N c)) =
        M ^ N * (D ^ 10 * M ^ 5 * (D ^ es.length * monoK5Count N c)) := by ac_rfl
    rw [hL]
    exact Nat.le_trans hstep2 (by rw [hstep3]; exact Nat.le_trans hstep4 (Nat.le_of_eq htot))
  have hpow_pos : ∀ {a : Nat}, 0 < a → ∀ n, 0 < a ^ n := by
    intro a ha n
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h1 (hpow_pos hM N)) (hpow_pos hD es.length)

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def fallFact : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => fallFact k n * (n - k)

def chooseK : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => finSum n (fun i => chooseK k i)

private theorem fallFact_shift (k n : Nat) :
    fallFact (k + 1) (n + 1) = (n + 1) * fallFact k n := by
  induction k with
  | zero => simp [fallFact]
  | succ k ih =>
    rw [fallFact, ih, Nat.succ_sub_succ, fallFact, Nat.mul_assoc]

private theorem fallFact_zero_of_lt (k n : Nat) (h : n < k) : fallFact k n = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [fallFact]
    by_cases hlt : n < k
    · rw [ih hlt]; simp
    · have : n - k = 0 := by omega
      rw [this]; simp

theorem fact_mul_chooseK (k n : Nat) : fact k * chooseK k n = fallFact k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ihk =>
    induction n with
    | zero => simp [chooseK, finSum, fallFact]
    | succ m ihm =>
      change fact (k + 1) * (chooseK (k + 1) m + chooseK k m) = fallFact (k + 1) (m + 1)
      rw [Nat.mul_add, ihm]
      have hstep : fact (k + 1) * chooseK k m = (k + 1) * fallFact k m := by
        simp only [fact, Nat.mul_assoc, ihk]
      rw [hstep, fallFact_shift]
      by_cases hlt : m < k
      · rw [fallFact_zero_of_lt k m hlt, fallFact_zero_of_lt (k + 1) m (by omega)]; simp
      · simp only [fallFact]
        rw [Nat.mul_comm (k + 1) (fallFact k m), ← Nat.mul_add,
            show (m - k) + (k + 1) = m + 1 by omega, Nat.mul_comm]

theorem finSum_trunc (m b : Nat) (f : Nat → Nat) (hbm : b ≤ m) :
    finSum m (fun i => if i < b then f i else 0) = finSum b f := by
  induction m with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; rfl
  | succ k ih =>
    simp only [finSum]
    by_cases hbk : b ≤ k
    · have hnot : ¬(k < b) := by omega
      simp [hnot, ih hbk]
    · have hbe : b = k + 1 := by omega
      subst hbe
      have hlt : k < k + 1 := Nat.lt_succ_self k
      simp only [hlt, ↓reduceIte, finSum]
      congr 1
      apply finSum_congr; intro i hi
      have : i < k + 1 := by omega
      simp [this]

/-- Canonical binomial identity: `120 * choose5 N = N * (N - 1) * (N - 2) * (N - 3) * (N - 4)`! -/
theorem choose5_formula (N : Nat) :
    120 * choose5 N = N * (N - 1) * (N - 2) * (N - 3) * (N - 4) := by
  have h5 : choose5 N = chooseK 5 N := by
    unfold choose5 count5Tuples
    -- Peel inner layers one at a time by swapping the largest variable outward:
    have hsw : ∀ (g : Nat → Nat → Nat → Nat → Nat → Nat),
        finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => finSum N (fun i4 => g i0 i1 i2 i3 i4))))) =
        finSum N (fun i4 => finSum N (fun i3 => finSum N (fun i2 => finSum N (fun i1 => finSum N (fun i0 => g i0 i1 i2 i3 i4))))) := by
      intro g
      -- Step 1: move i4 out past i3, i2, i1, i0
      have p1 : ∀ a b c, finSum N (fun i3 => finSum N (fun i4 => g a b c i3 i4)) =
          finSum N (fun i4 => finSum N (fun i3 => g a b c i3 i4)) := fun _ _ _ => finSum_swap N N _
      have p2 : ∀ a b, finSum N (fun i2 => finSum N (fun i3 => finSum N (fun i4 => g a b i2 i3 i4))) =
          finSum N (fun i4 => finSum N (fun i2 => finSum N (fun i3 => g a b i2 i3 i4))) := fun a b => by
        rw [finSum_congr (fun i2 _ => p1 a b i2), finSum_swap N N]
      have p3 : ∀ a, finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => finSum N (fun i4 => g a i1 i2 i3 i4)))) =
          finSum N (fun i4 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => g a i1 i2 i3 i4)))) := fun a => by
        rw [finSum_congr (fun i1 _ => p2 a i1), finSum_swap N N]
      have p4 : finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => finSum N (fun i4 => g i0 i1 i2 i3 i4))))) =
          finSum N (fun i4 => finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => g i0 i1 i2 i3 i4))))) := by
        rw [finSum_congr (fun i0 _ => p3 i0), finSum_swap N N]
      rw [p4]; apply finSum_congr; intro i4 _
      -- Step 2: move i3 out past i2, i1, i0
      have q1 : ∀ a b, finSum N (fun i2 => finSum N (fun i3 => g a b i2 i3 i4)) =
          finSum N (fun i3 => finSum N (fun i2 => g a b i2 i3 i4)) := fun _ _ => finSum_swap N N _
      have q2 : ∀ a, finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => g a i1 i2 i3 i4))) =
          finSum N (fun i3 => finSum N (fun i1 => finSum N (fun i2 => g a i1 i2 i3 i4))) := fun a => by
        rw [finSum_congr (fun i1 _ => q1 a i1), finSum_swap N N]
      rw [finSum_congr (fun i0 _ => q2 i0), finSum_swap N N]; apply finSum_congr; intro i3 _
      -- Step 3: move i2 out past i1, i0
      have r1 : ∀ a, finSum N (fun i1 => finSum N (fun i2 => g a i1 i2 i3 i4)) =
          finSum N (fun i2 => finSum N (fun i1 => g a i1 i2 i3 i4)) := fun _ => finSum_swap N N _
      rw [finSum_congr (fun i0 _ => r1 i0), finSum_swap N N]; apply finSum_congr; intro i2 _
      -- Step 4: swap i0 and i1
      exact finSum_swap N N _
    rw [hsw]
    simp only [chooseK]
    apply finSum_congr; intro i4 hi4
    rw [← finSum_trunc N i4 _ (by omega)]; apply finSum_congr; intro i3 hi3
    by_cases h34 : i3 < i4
    · simp only [h34, ↓reduceIte]
      rw [← finSum_trunc N i3 _ (by omega)]; apply finSum_congr; intro i2 hi2
      by_cases h23 : i2 < i3
      · simp only [h23, ↓reduceIte]
        rw [← finSum_trunc N i2 _ (by omega)]; apply finSum_congr; intro i1 hi1
        by_cases h12 : i1 < i2
        · simp only [h12, ↓reduceIte]
          rw [← finSum_trunc N i1 _ (by omega)]; apply finSum_congr; intro i0 hi0
          by_cases h01 : i0 < i1
          · have hcond : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < N := ⟨h01, h12, h23, h34, hi4⟩
            simp [h01, hcond]
          · simp [h01]
        · simp only [h12, ↓reduceIte]
          exact Eq.trans (finSum_congr (fun i0 _ => by simp)) (finSum_zero N)
      · simp only [h23, ↓reduceIte]
        exact Eq.trans (finSum_congr (fun i1 _ => Eq.trans (finSum_congr (fun i0 _ => by simp)) (finSum_zero N))) (finSum_zero N)
    · simp only [h34, ↓reduceIte]
      exact Eq.trans (finSum_congr (fun i2 _ => Eq.trans (finSum_congr (fun i1 _ => Eq.trans (finSum_congr (fun i0 _ => by simp)) (finSum_zero N))) (finSum_zero N))) (finSum_zero N)
  rw [h5]
  have hf := fact_mul_chooseK 5 N
  simp only [fact, fallFact, Nat.one_mul, Nat.sub_zero] at hf
  exact hf


/-! ## Section 3: Exact Bipartite Balanced Sign-Refinement Theorem for K_5 -/

def sgnB (b1 b2 : Bool) : Int := if b1 == b2 then 1 else -1

def prod10Int (W : Nat → Nat → Int) (x0 x1 x2 x3 x4 : Nat) : Int :=
  W x0 x1 * W x0 x2 * W x0 x3 * W x0 x4 *
  W x1 x2 * W x1 x3 * W x1 x4 *
  W x2 x3 * W x2 x4 * W x3 x4

def homK5Int (M : Nat) (W : Nat → Nat → Int) : Int :=
  finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 =>
    finSumInt M (fun x3 => finSumInt M (fun x4 => prod10Int W x0 x1 x2 x3 x4)))))

def Wlift (M : Nat) (W0 A : Nat → Nat → Int) (u v : Nat) : Int :=
  let x := if u < M then u else u - M
  let y := if v < M then v else v - M
  W0 x y + sgnB (decide (M ≤ u)) (decide (M ≤ v)) * A x y

def prod10Sign (W0 A : Nat → Nat → Int) (x0 x1 x2 x3 x4 : Nat) (b0 b1 b2 b3 b4 : Bool) : Int :=
  (W0 x0 x1 + sgnB b0 b1 * A x0 x1) * (W0 x0 x2 + sgnB b0 b2 * A x0 x2) *
  (W0 x0 x3 + sgnB b0 b3 * A x0 x3) * (W0 x0 x4 + sgnB b0 b4 * A x0 x4) *
  (W0 x1 x2 + sgnB b1 b2 * A x1 x2) * (W0 x1 x3 + sgnB b1 b3 * A x1 x3) *
  (W0 x1 x4 + sgnB b1 b4 * A x1 x4) * (W0 x2 x3 + sgnB b2 b3 * A x2 x3) *
  (W0 x2 x4 + sgnB b2 b4 * A x2 x4) * (W0 x3 x4 + sgnB b3 b4 * A x3 x4)

def signAvg32 (W0 A : Nat → Nat → Int) (x0 x1 x2 x3 x4 : Nat) : Int :=
  boolSum (fun b0 => boolSum (fun b1 => boolSum (fun b2 => boolSum (fun b3 => boolSum (fun b4 =>
    prod10Sign W0 A x0 x1 x2 x3 x4 b0 b1 b2 b3 b4)))))

def c4TermInt (W0 A : Nat → Nat → Int) (a b c d e : Nat) : Int :=
  A a b * A b c * A c d * A d a *
  W0 a c * W0 b d *
  W0 e a * W0 e b * W0 e c * W0 e d

def sum15C4Int (W0 A : Nat → Nat → Int) (x0 x1 x2 x3 x4 : Nat) : Int :=
  c4TermInt W0 A x0 x1 x2 x3 x4 + c4TermInt W0 A x0 x1 x3 x2 x4 + c4TermInt W0 A x0 x2 x1 x3 x4 +
  c4TermInt W0 A x0 x1 x2 x4 x3 + c4TermInt W0 A x0 x1 x4 x2 x3 + c4TermInt W0 A x0 x2 x1 x4 x3 +
  c4TermInt W0 A x0 x1 x3 x4 x2 + c4TermInt W0 A x0 x1 x4 x3 x2 + c4TermInt W0 A x0 x3 x1 x4 x2 +
  c4TermInt W0 A x0 x2 x3 x4 x1 + c4TermInt W0 A x0 x2 x4 x3 x1 + c4TermInt W0 A x0 x3 x2 x4 x1 +
  c4TermInt W0 A x1 x2 x3 x4 x0 + c4TermInt W0 A x1 x2 x4 x3 x0 + c4TermInt W0 A x1 x3 x2 x4 x0

def quarticC4Int (M : Nat) (W0 A : Nat → Nat → Int) : Int :=
  finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 =>
    finSumInt M (fun x3 => finSumInt M (fun x4 => c4TermInt W0 A x0 x1 x2 x3 x4)))))

/-! ### Step 2A: Elementary Sign-Averaging Building Blocks -/

private theorem boolSum_swap (f : Bool → Bool → Int) :
    boolSum (fun a => boolSum (fun b => f a b)) = boolSum (fun b => boolSum (fun a => f a b)) := by
  unfold boolSum; dsimp only; omega

private theorem boolSum_const (c : Int) : boolSum (fun _ => c) = 2 * c := by
  unfold boolSum; dsimp only; omega

private theorem boolSum_mul_left (c : Int) (f : Bool → Int) :
    boolSum (fun b => c * f b) = c * boolSum f := by
  unfold boolSum; rw [Int.mul_add]

private theorem boolSum_mul_right (c : Int) (f : Bool → Int) :
    boolSum (fun b => f b * c) = boolSum f * c := by
  unfold boolSum; rw [Int.add_mul]

private theorem boolSum_linear (b0 : Bool) (w a : Int) :
    boolSum (fun b => w + sgnB b0 b * a) = 2 * w := by
  unfold boolSum sgnB; cases b0 <;> simp <;> omega

private theorem boolSum_pair (b0 b1 : Bool) (w0 a0 w1 a1 : Int) :
    boolSum (fun b => (w0 + sgnB b0 b * a0) * (w1 + sgnB b1 b * a1)) =
    2 * (w0 * w1 + sgnB b0 b1 * (a0 * a1)) := by
  unfold boolSum sgnB
  cases b0 <;> cases b1 <;> simp [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] <;> omega

private theorem boolSum_triple (p0 q0 p1 q1 p2 q2 : Int) :
    boolSum (fun b0 => boolSum (fun b1 =>
      (p0 + sgnB b0 b1 * q0) * (p1 + sgnB b0 b1 * q1) * (p2 + sgnB b0 b1 * q2))) =
    4 * (p0 * p1 * p2 + p0 * q1 * q2 + q0 * p1 * q2 + q0 * q1 * p2) := by
  unfold boolSum sgnB; dsimp only
  simp [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]; omega

/-! ### Step 2B: Symmetry of `prod10Int`, `signAvg32`, `sum15C4Int` under S_5 Adjacent Transpositions -/

private theorem sgnB_comm (b1 b2 : Bool) : sgnB b1 b2 = sgnB b2 b1 := by
  cases b1 <;> cases b2 <;> rfl

private theorem c4TermInt_sym_cycle (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (a b c d e : Nat) :
    c4TermInt W0 A b c d a e = c4TermInt W0 A a b c d e ∧
    c4TermInt W0 A d c b a e = c4TermInt W0 A a b c d e := by
  constructor
  · unfold c4TermInt; rw [hW b d, hW c a]; ac_rfl
  · unfold c4TermInt; rw [hA d c, hA c b, hA b a, hA a d, hW d b, hW c a]; ac_rfl

private theorem c4TermInt_swap01 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (a b c d e : Nat) :
    c4TermInt W0 A b a c d e = c4TermInt W0 A a b d c e := by
  have h1 := (c4TermInt_sym_cycle W0 A hW hA a b d c e).2
  have h2 := (c4TermInt_sym_cycle W0 A hW hA c d b a e).1
  have h3 := (c4TermInt_sym_cycle W0 A hW hA d b a c e).1
  -- Direct check: b-a-c-d vs a-b-d-c: edges are {ba,ac,cd,db} vs {ab,bd,dc,ca}!
  unfold c4TermInt
  rw [hA b a, hA a c, hA c d, hA d b, hW b c, hW a d]; ac_rfl

-- Helper: the 3-term sum on 4 vertices (a,b,c,d) with apex e is symmetric under ANY swap of (a,b,c,d)!
private def sum3C4 (W0 A : Nat → Nat → Int) (a b c d e : Nat) : Int :=
  c4TermInt W0 A a b c d e + c4TermInt W0 A a b d c e + c4TermInt W0 A a c b d e

private theorem sum3C4_swap01 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (a b c d e : Nat) :
    sum3C4 W0 A b a c d e = sum3C4 W0 A a b c d e := by
  unfold sum3C4
  have t1 : c4TermInt W0 A b a c d e = c4TermInt W0 A a b d c e := by
    unfold c4TermInt; rw [hA b a, hA a c, hA c d, hA d b, hW b c, hW a d]; ac_rfl
  have t2 : c4TermInt W0 A b a d c e = c4TermInt W0 A a b c d e := by
    unfold c4TermInt; rw [hA b a, hA a d, hA d c, hA c b, hW b d, hW a c]; ac_rfl
  have t3 : c4TermInt W0 A b c a d e = c4TermInt W0 A a c b d e := by
    unfold c4TermInt; rw [hA b c, hA c a, hA a d, hA d b, hW b a]; ac_rfl
  rw [t1, t2, t3]; ac_rfl

private theorem sum3C4_swap12 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (a b c d e : Nat) :
    sum3C4 W0 A a c b d e = sum3C4 W0 A a b c d e := by
  unfold sum3C4
  have t1 : c4TermInt W0 A a c d b e = c4TermInt W0 A a b d c e := by
    unfold c4TermInt; rw [hA a c, hA c d, hA d b, hA b a, hW c b]; ac_rfl
  rw [t1]; ac_rfl

private theorem sum3C4_swap23 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (a b c d e : Nat) :
    sum3C4 W0 A a b d c e = sum3C4 W0 A a b c d e := by
  unfold sum3C4
  have t3 : c4TermInt W0 A a d b c e = c4TermInt W0 A a c b d e := by
    unfold c4TermInt; rw [hA a d, hA d b, hA b c, hA c a, hW d c]; ac_rfl
  rw [t3]; ac_rfl

private theorem sum15C4Int_eq_sum3 (W0 A : Nat → Nat → Int) (x0 x1 x2 x3 x4 : Nat) :
    sum15C4Int W0 A x0 x1 x2 x3 x4 =
    sum3C4 W0 A x0 x1 x2 x3 x4 + sum3C4 W0 A x0 x1 x2 x4 x3 +
    sum3C4 W0 A x0 x1 x3 x4 x2 + sum3C4 W0 A x0 x2 x3 x4 x1 +
    sum3C4 W0 A x1 x2 x3 x4 x0 := by
  unfold sum15C4Int sum3C4; ac_rfl

private theorem sum15C4Int_swap01 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    sum15C4Int W0 A x1 x0 x2 x3 x4 = sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  rw [sum15C4Int_eq_sum3, sum15C4Int_eq_sum3]
  rw [sum3C4_swap01 W0 A hW hA x0 x1 x2 x3 x4,
      sum3C4_swap01 W0 A hW hA x0 x1 x2 x4 x3,
      sum3C4_swap01 W0 A hW hA x0 x1 x3 x4 x2]; ac_rfl

private theorem sum15C4Int_swap12 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    sum15C4Int W0 A x0 x2 x1 x3 x4 = sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  rw [sum15C4Int_eq_sum3, sum15C4Int_eq_sum3]
  rw [sum3C4_swap12 W0 A hW hA x0 x1 x2 x3 x4,
      sum3C4_swap12 W0 A hW hA x0 x1 x2 x4 x3,
      sum3C4_swap01 W0 A hW hA x1 x2 x3 x4 x0]; ac_rfl

private theorem sum15C4Int_swap23 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    sum15C4Int W0 A x0 x1 x3 x2 x4 = sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  rw [sum15C4Int_eq_sum3, sum15C4Int_eq_sum3]
  rw [sum3C4_swap23 W0 A hW hA x0 x1 x2 x3 x4,
      sum3C4_swap12 W0 A hW hA x0 x2 x3 x4 x1,
      sum3C4_swap12 W0 A hW hA x1 x2 x3 x4 x0]; ac_rfl

private theorem sum15C4Int_swap34 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    sum15C4Int W0 A x0 x1 x2 x4 x3 = sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  rw [sum15C4Int_eq_sum3, sum15C4Int_eq_sum3]
  rw [sum3C4_swap23 W0 A hW hA x0 x1 x3 x4 x2,
      sum3C4_swap23 W0 A hW hA x0 x2 x3 x4 x1,
      sum3C4_swap23 W0 A hW hA x1 x2 x3 x4 x0]; ac_rfl

private theorem prod10Int_swap01 (W : Nat → Nat → Int) (hW : ∀ x y, W x y = W y x)
    (x0 x1 x2 x3 x4 : Nat) : prod10Int W x1 x0 x2 x3 x4 = prod10Int W x0 x1 x2 x3 x4 := by
  unfold prod10Int; rw [hW x1 x0]; ac_rfl

private theorem prod10Int_swap12 (W : Nat → Nat → Int) (hW : ∀ x y, W x y = W y x)
    (x0 x1 x2 x3 x4 : Nat) : prod10Int W x0 x2 x1 x3 x4 = prod10Int W x0 x1 x2 x3 x4 := by
  unfold prod10Int; rw [hW x2 x1]; ac_rfl

private theorem prod10Int_swap23 (W : Nat → Nat → Int) (hW : ∀ x y, W x y = W y x)
    (x0 x1 x2 x3 x4 : Nat) : prod10Int W x0 x1 x3 x2 x4 = prod10Int W x0 x1 x2 x3 x4 := by
  unfold prod10Int; rw [hW x3 x2]; ac_rfl

private theorem prod10Int_swap34 (W : Nat → Nat → Int) (hW : ∀ x y, W x y = W y x)
    (x0 x1 x2 x3 x4 : Nat) : prod10Int W x0 x1 x2 x4 x3 = prod10Int W x0 x1 x2 x3 x4 := by
  unfold prod10Int; rw [hW x4 x3]; ac_rfl

private theorem signAvg32_swap01 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    signAvg32 W0 A x1 x0 x2 x3 x4 = signAvg32 W0 A x0 x1 x2 x3 x4 := by
  unfold signAvg32; rw [boolSum_swap]
  congr 1; funext b0; congr 1; funext b1; congr 1; funext b2; congr 1; funext b3; congr 1; funext b4
  unfold prod10Sign; rw [hW x1 x0, hA x1 x0, sgnB_comm b1 b0]; ac_rfl

private theorem signAvg32_swap12 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    signAvg32 W0 A x0 x2 x1 x3 x4 = signAvg32 W0 A x0 x1 x2 x3 x4 := by
  unfold signAvg32
  congr 1; funext b0; rw [boolSum_swap]
  congr 1; funext b1; congr 1; funext b2; congr 1; funext b3; congr 1; funext b4
  unfold prod10Sign; rw [hW x2 x1, hA x2 x1, sgnB_comm b2 b1]; ac_rfl

private theorem signAvg32_swap23 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    signAvg32 W0 A x0 x1 x3 x2 x4 = signAvg32 W0 A x0 x1 x2 x3 x4 := by
  unfold signAvg32
  congr 1; funext b0; congr 1; funext b1; rw [boolSum_swap]
  congr 1; funext b2; congr 1; funext b3; congr 1; funext b4
  unfold prod10Sign; rw [hW x3 x2, hA x3 x2, sgnB_comm b3 b2]; ac_rfl

private theorem signAvg32_swap34 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat) :
    signAvg32 W0 A x0 x1 x2 x4 x3 = signAvg32 W0 A x0 x1 x2 x3 x4 := by
  unfold signAvg32
  congr 1; funext b0; congr 1; funext b1; congr 1; funext b2; rw [boolSum_swap]
  congr 1; funext b3; congr 1; funext b4
  unfold prod10Sign; rw [hW x4 x3, hA x4 x3, sgnB_comm b4 b3]; ac_rfl

/-! ### Step 2C: The 3 Canonical Bipartite Configurations (5+0, 4+1, 3+2) -/

private theorem signAvg32_case_50 (W0 A : Nat → Nat → Int) (x0 x1 x2 x3 x4 : Nat)
    (h01 : A x0 x1 = 0) (h02 : A x0 x2 = 0) (h03 : A x0 x3 = 0) (h04 : A x0 x4 = 0)
    (h12 : A x1 x2 = 0) (h13 : A x1 x3 = 0) (h14 : A x1 x4 = 0)
    (h23 : A x2 x3 = 0) (h24 : A x2 x4 = 0) (h34 : A x3 x4 = 0) :
    signAvg32 W0 A x0 x1 x2 x3 x4 =
    32 * prod10Int W0 x0 x1 x2 x3 x4 + 32 * sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  have hsum : sum15C4Int W0 A x0 x1 x2 x3 x4 = 0 := by
    unfold sum15C4Int c4TermInt
    simp [h01, h02, h03, h12, h13, h14, h23, h24, h34]
  rw [hsum]; simp only [Int.mul_zero, Int.add_zero]
  unfold signAvg32 prod10Sign prod10Int
  simp only [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
    Int.mul_zero, Int.add_zero, boolSum_const]
  omega

private theorem signAvg32_case_41 (W0 A : Nat → Nat → Int)
    (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat)
    (h12 : A x1 x2 = 0) (h13 : A x1 x3 = 0) (h14 : A x1 x4 = 0)
    (h23 : A x2 x3 = 0) (h24 : A x2 x4 = 0) (h34 : A x3 x4 = 0) :
    signAvg32 W0 A x0 x1 x2 x3 x4 =
    32 * prod10Int W0 x0 x1 x2 x3 x4 + 32 * sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  have h21 : A x2 x1 = 0 := by rw [hA]; exact h12
  have h31 : A x3 x1 = 0 := by rw [hA]; exact h13
  have h41 : A x4 x1 = 0 := by rw [hA]; exact h14
  have h32 : A x3 x2 = 0 := by rw [hA]; exact h23
  have h42 : A x4 x2 = 0 := by rw [hA]; exact h24
  have h43 : A x4 x3 = 0 := by rw [hA]; exact h34
  have hsum : sum15C4Int W0 A x0 x1 x2 x3 x4 = 0 := by
    unfold sum15C4Int c4TermInt
    simp [h12, h13, h14, h23, h24, h34, h21, h31, h41, h32, h42, h43]
  rw [hsum]; simp only [Int.mul_zero, Int.add_zero]
  unfold signAvg32 prod10Sign
  simp only [h12, h13, h14, h23, h24, h34, Int.mul_zero, Int.add_zero]
  -- Pull out each factor depending ONLY on b4, b3, b2, b1 in turn!
  let tail := W0 x1 x2 * W0 x1 x3 * W0 x1 x4 * W0 x2 x3 * W0 x2 x4 * W0 x3 x4
  have hstep : ∀ b0 b1 b2 b3 b4,
      (W0 x0 x1 + sgnB b0 b1 * A x0 x1) * (W0 x0 x2 + sgnB b0 b2 * A x0 x2) *
      (W0 x0 x3 + sgnB b0 b3 * A x0 x3) * (W0 x0 x4 + sgnB b0 b4 * A x0 x4) *
      W0 x1 x2 * W0 x1 x3 * W0 x1 x4 * W0 x2 x3 * W0 x2 x4 * W0 x3 x4 =
      tail * ((W0 x0 x1 + sgnB b0 b1 * A x0 x1) * ((W0 x0 x2 + sgnB b0 b2 * A x0 x2) *
        ((W0 x0 x3 + sgnB b0 b3 * A x0 x3) * (W0 x0 x4 + sgnB b0 b4 * A x0 x4)))) := by
    intro b0 b1 b2 b3 b4; dsimp only [tail]; ac_rfl
  simp only [hstep, boolSum_mul_left, boolSum_mul_right, boolSum_linear, boolSum_const]
  unfold prod10Int; dsimp only [tail]
  have h32 : ∀ a b c d : Int,
      2 * a * (2 * b * (2 * c * (2 * (2 * d)))) = (2 * 2 * 2 * 2 * 2) * (a * b * c * d) :=
    fun _ _ _ _ => by ac_rfl
  rw [h32, show (2 * 2 * 2 * 2 * 2 : Int) = 32 from rfl]
  ac_rfl

private theorem signAvg32_case_32 (W0 A : Nat → Nat → Int)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x) (x0 x1 x2 x3 x4 : Nat)
    (h01 : A x0 x1 = 0) (h23 : A x2 x3 = 0) (h24 : A x2 x4 = 0) (h34 : A x3 x4 = 0) :
    signAvg32 W0 A x0 x1 x2 x3 x4 =
    32 * prod10Int W0 x0 x1 x2 x3 x4 + 32 * sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  have h32 : A x3 x2 = 0 := by rw [hA]; exact h23
  have h42 : A x4 x2 = 0 := by rw [hA]; exact h24
  have h43 : A x4 x3 = 0 := by rw [hA]; exact h34
  let C := W0 x0 x1 * W0 x2 x3 * W0 x2 x4 * W0 x3 x4
  let P2 := W0 x0 x2 * W0 x1 x2
  let Q2 := A x0 x2 * A x1 x2
  let P3 := W0 x0 x3 * W0 x1 x3
  let Q3 := A x0 x3 * A x1 x3
  let P4 := W0 x0 x4 * W0 x1 x4
  let Q4 := A x0 x4 * A x1 x4
  have hLHS : signAvg32 W0 A x0 x1 x2 x3 x4 =
      32 * C * (P2 * P3 * P4 + P2 * Q3 * Q4 + Q2 * P3 * Q4 + Q2 * Q3 * P4) := by
    unfold signAvg32 prod10Sign
    simp only [h01, h23, h24, h34, Int.mul_zero, Int.add_zero]
    have hre : ∀ b0 b1 b2 b3 b4,
        W0 x0 x1 * (W0 x0 x2 + sgnB b0 b2 * A x0 x2) * (W0 x0 x3 + sgnB b0 b3 * A x0 x3) *
        (W0 x0 x4 + sgnB b0 b4 * A x0 x4) * (W0 x1 x2 + sgnB b1 b2 * A x1 x2) *
        (W0 x1 x3 + sgnB b1 b3 * A x1 x3) * (W0 x1 x4 + sgnB b1 b4 * A x1 x4) *
        W0 x2 x3 * W0 x2 x4 * W0 x3 x4 =
        C * (((W0 x0 x2 + sgnB b0 b2 * A x0 x2) * (W0 x1 x2 + sgnB b1 b2 * A x1 x2)) *
             (((W0 x0 x3 + sgnB b0 b3 * A x0 x3) * (W0 x1 x3 + sgnB b1 b3 * A x1 x3)) *
              ((W0 x0 x4 + sgnB b0 b4 * A x0 x4) * (W0 x1 x4 + sgnB b1 b4 * A x1 x4)))) := by
      intro b0 b1 b2 b3 b4; dsimp only [C]; ac_rfl
    simp only [hre, boolSum_mul_left, boolSum_mul_right, boolSum_pair]
    change C * boolSum (fun b0 => boolSum (fun b1 =>
        2 * (P2 + sgnB b0 b1 * Q2) * (2 * (P3 + sgnB b0 b1 * Q3) * (2 * (P4 + sgnB b0 b1 * Q4))))) = _
    have hre2 : ∀ b0 b1,
        2 * (P2 + sgnB b0 b1 * Q2) * (2 * (P3 + sgnB b0 b1 * Q3) * (2 * (P4 + sgnB b0 b1 * Q4))) =
        8 * ((P2 + sgnB b0 b1 * Q2) * (P3 + sgnB b0 b1 * Q3) * (P4 + sgnB b0 b1 * Q4)) := by
      intro b0 b1
      have : ∀ x y z : Int, 2 * x * (2 * y * (2 * z)) = (2 * 2 * 2) * (x * y * z) := fun x y z => by ac_rfl
      exact this _ _ _
    simp only [hre2, boolSum_mul_left, boolSum_triple]
    have h84 : ∀ x : Int, C * (8 * (4 * x)) = 32 * C * x := by
      intro x
      have : C * (8 * (4 * x)) = (8 * 4) * C * x := by ac_rfl
      exact this
    exact h84 _
  have hRHS : sum15C4Int W0 A x0 x1 x2 x3 x4 =
      C * (P2 * Q3 * Q4 + Q2 * P3 * Q4 + Q2 * Q3 * P4) := by
    have z1 : c4TermInt W0 A x0 x1 x2 x3 x4 = 0 := by unfold c4TermInt; simp [h01]
    have z2 : c4TermInt W0 A x0 x1 x3 x2 x4 = 0 := by unfold c4TermInt; simp [h01]
    have z4 : c4TermInt W0 A x0 x1 x2 x4 x3 = 0 := by unfold c4TermInt; simp [h01]
    have z5 : c4TermInt W0 A x0 x1 x4 x2 x3 = 0 := by unfold c4TermInt; simp [h01]
    have z7 : c4TermInt W0 A x0 x1 x3 x4 x2 = 0 := by unfold c4TermInt; simp [h01]
    have z8 : c4TermInt W0 A x0 x1 x4 x3 x2 = 0 := by unfold c4TermInt; simp [h01]
    have z10 : c4TermInt W0 A x0 x2 x3 x4 x1 = 0 := by unfold c4TermInt; simp [h23]
    have z11 : c4TermInt W0 A x0 x2 x4 x3 x1 = 0 := by unfold c4TermInt; simp [h24]
    have z12 : c4TermInt W0 A x0 x3 x2 x4 x1 = 0 := by unfold c4TermInt; simp [h32]
    have z13 : c4TermInt W0 A x1 x2 x3 x4 x0 = 0 := by unfold c4TermInt; simp [h23]
    have z14 : c4TermInt W0 A x1 x2 x4 x3 x0 = 0 := by unfold c4TermInt; simp [h24]
    have z15 : c4TermInt W0 A x1 x3 x2 x4 x0 = 0 := by unfold c4TermInt; simp [h32]
    have t1 : c4TermInt W0 A x0 x2 x1 x3 x4 = C * (Q2 * Q3 * P4) := by
      unfold c4TermInt; dsimp only [C, Q2, Q3, P4]
      rw [hA x2 x1, hA x3 x0, hW x4 x0, hW x4 x1, hW x4 x2, hW x4 x3]; ac_rfl
    have t2 : c4TermInt W0 A x0 x2 x1 x4 x3 = C * (Q2 * P3 * Q4) := by
      unfold c4TermInt; dsimp only [C, Q2, P3, Q4]
      rw [hA x2 x1, hA x4 x0, hW x3 x0, hW x3 x1, hW x3 x2]; ac_rfl
    have t3 : c4TermInt W0 A x0 x3 x1 x4 x2 = C * (P2 * Q3 * Q4) := by
      unfold c4TermInt; dsimp only [C, P2, Q3, Q4]
      rw [hA x3 x1, hA x4 x0, hW x2 x0, hW x2 x1]; ac_rfl
    unfold sum15C4Int
    rw [z1, z2, z4, z5, z7, z8, z10, z11, z12, z13, z14, z15, t1, t2, t3]
    simp only [Int.zero_add, Int.add_zero, Int.mul_add]; ac_rfl
  have hP0 : prod10Int W0 x0 x1 x2 x3 x4 = C * (P2 * P3 * P4) := by
    unfold prod10Int; dsimp only [C, P2, P3, P4]; ac_rfl
  rw [hLHS, hRHS, hP0]
  simp only [Int.mul_add, Int.mul_assoc]; ac_rfl

/-! ### Step 2D: Master Pointwise Identity (All 32 Side Assignments via 5-Wire Bubble Sort!) -/

theorem signAvg32_bipartite (W0 A : Nat → Nat → Int) (side : Nat → Bool)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x)
    (hBip : ∀ x y, side x = side y → A x y = 0)
    (x0 x1 x2 x3 x4 : Nat) :
    signAvg32 W0 A x0 x1 x2 x3 x4 =
    32 * prod10Int W0 x0 x1 x2 x3 x4 + 32 * sum15C4Int W0 A x0 x1 x2 x3 x4 := by
  -- Goal predicate P(a,b,c,d,e) is invariant under all 4 adjacent swaps!
  let P (a b c d e : Nat) : Prop :=
    signAvg32 W0 A a b c d e = 32 * prod10Int W0 a b c d e + 32 * sum15C4Int W0 A a b c d e
  have sw01 : ∀ a b c d e, P b a c d e → P a b c d e := fun a b c d e h => by
    dsimp only [P] at h ⊢
    rw [← signAvg32_swap01 W0 A hW hA, ← prod10Int_swap01 W0 hW, ← sum15C4Int_swap01 W0 A hW hA]; exact h
  have sw12 : ∀ a b c d e, P a c b d e → P a b c d e := fun a b c d e h => by
    dsimp only [P] at h ⊢
    rw [← signAvg32_swap12 W0 A hW hA, ← prod10Int_swap12 W0 hW, ← sum15C4Int_swap12 W0 A hW hA]; exact h
  have sw23 : ∀ a b c d e, P a b d c e → P a b c d e := fun a b c d e h => by
    dsimp only [P] at h ⊢
    rw [← signAvg32_swap23 W0 A hW hA, ← prod10Int_swap23 W0 hW, ← sum15C4Int_swap23 W0 A hW hA]; exact h
  have sw34 : ∀ a b c d e, P a b c e d → P a b c d e := fun a b c d e h => by
    dsimp only [P] at h ⊢
    rw [← signAvg32_swap34 W0 A hW hA, ← prod10Int_swap34 W0 hW, ← sum15C4Int_swap34 W0 A hW hA]; exact h
  -- Prove P for any sorted sequence (all true before all false, or vice versa via flip!):
  have hsorted : ∀ a b c d e,
      (side a = true → side b = true → side c = true → side d = true → side e = true → P a b c d e) ∧
      (side a = true → side b = false → side c = false → side d = false → side e = false → P a b c d e) ∧
      (side a = true → side b = true → side c = false → side d = false → side e = false → P a b c d e) ∧
      (side a = true → side b = true → side c = true → side d = false → side e = false → P a b c d e) ∧
      (side a = true → side b = true → side c = true → side d = true → side e = false → P a b c d e) ∧
      (side a = false → side b = false → side c = false → side d = false → side e = false → P a b c d e) := by
    intro a b c d e
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ha hb hc hd he
      exact signAvg32_case_50 W0 A a b c d e
        (hBip _ _ (by rw [ha, hb])) (hBip _ _ (by rw [ha, hc])) (hBip _ _ (by rw [ha, hd])) (hBip _ _ (by rw [ha, he]))
        (hBip _ _ (by rw [hb, hc])) (hBip _ _ (by rw [hb, hd])) (hBip _ _ (by rw [hb, he]))
        (hBip _ _ (by rw [hc, hd])) (hBip _ _ (by rw [hc, he])) (hBip _ _ (by rw [hd, he]))
    · intro _ hb hc hd he
      exact signAvg32_case_41 W0 A hA a b c d e
        (hBip _ _ (by rw [hb, hc])) (hBip _ _ (by rw [hb, hd])) (hBip _ _ (by rw [hb, he]))
        (hBip _ _ (by rw [hc, hd])) (hBip _ _ (by rw [hc, he])) (hBip _ _ (by rw [hd, he]))
    · intro ha hb hc hd he
      exact signAvg32_case_32 W0 A hW hA a b c d e
        (hBip _ _ (by rw [ha, hb])) (hBip _ _ (by rw [hc, hd])) (hBip _ _ (by rw [hc, he])) (hBip _ _ (by rw [hd, he]))
    · intro ha hb hc hd he
      -- (T,T,T,F,F) -> move (d,e) to front: (d,e,a,b,c) which is (F,F,T,T,T)!
      apply sw23; apply sw12; apply sw01 -- (d,a,b,c,e)
      apply sw34; apply sw23; apply sw12 -- (d,e,a,b,c)
      exact signAvg32_case_32 W0 A hW hA d e a b c
        (hBip _ _ (by rw [hd, he])) (hBip _ _ (by rw [ha, hb])) (hBip _ _ (by rw [ha, hc])) (hBip _ _ (by rw [hb, hc]))
    · intro ha hb hc hd _
      -- (T,T,T,T,F) -> move e to front: (e,a,b,c,d)!
      apply sw34; apply sw23; apply sw12; apply sw01
      exact signAvg32_case_41 W0 A hA e a b c d
        (hBip _ _ (by rw [ha, hb])) (hBip _ _ (by rw [ha, hc])) (hBip _ _ (by rw [ha, hd]))
        (hBip _ _ (by rw [hb, hc])) (hBip _ _ (by rw [hb, hd])) (hBip _ _ (by rw [hc, hd]))
    · intro ha hb hc hd he
      exact signAvg32_case_50 W0 A a b c d e
        (hBip _ _ (by rw [ha, hb])) (hBip _ _ (by rw [ha, hc])) (hBip _ _ (by rw [ha, hd])) (hBip _ _ (by rw [ha, he]))
        (hBip _ _ (by rw [hb, hc])) (hBip _ _ (by rw [hb, hd])) (hBip _ _ (by rw [hb, he]))
        (hBip _ _ (by rw [hc, hd])) (hBip _ _ (by rw [hc, he])) (hBip _ _ (by rw [hd, he]))
  -- Sort 5 elements by `side` (true first) via 4-pass insertion sort!
  have ins2 : ∀ a b c d e, (side b = true → side a = true) →
      (side a = true → side b = true → P a b c d e) →
      (side a = true → side b = false → P a b c d e) →
      (side a = false → side b = false → P a b c d e) → P a b c d e := by
    intro a b c d e hord h1 h2 h3
    cases ha : side a <;> cases hb : side b
    · exact h3 ha hb
    · exfalso; have := hord hb; rw [ha] at this; cases this
    · exact h2 ha hb
    · exact h1 ha hb
  -- Actually even simpler: 2-element conditional swap combinators!
  have s01 : ∀ a b c d e, (∀ u v, (side v = true → side u = true) → P u v c d e) → P a b c d e := by
    intro a b c d e h
    cases ha : side a <;> cases hb : side b
    · exact h a b (by intro hf; rw [hb] at hf; cases hf)
    · exact sw01 a b c d e (h b a (by intro _; exact hb))
    · exact h a b (by intro _; exact ha)
    · exact h a b (by intro _; exact ha)
  have s12 : ∀ a b c d e, (∀ u v, (side v = true → side u = true) → P a u v d e) → P a b c d e := by
    intro a b c d e h
    cases hb : side b <;> cases hc : side c
    · exact h b c (by intro hf; rw [hc] at hf; cases hf)
    · exact sw12 a b c d e (h c b (by intro _; exact hc))
    · exact h b c (by intro _; exact hb)
    · exact h b c (by intro _; exact hb)
  have s23 : ∀ a b c d e, (∀ u v, (side v = true → side u = true) → P a b u v e) → P a b c d e := by
    intro a b c d e h
    cases hc : side c <;> cases hd : side d
    · exact h c d (by intro hf; rw [hd] at hf; cases hf)
    · exact sw23 a b c d e (h d c (by intro _; exact hd))
    · exact h c d (by intro _; exact hc)
    · exact h c d (by intro _; exact hc)
  have s34 : ∀ a b c d e, (∀ u v, (side v = true → side u = true) → P a b c u v) → P a b c d e := by
    intro a b c d e h
    cases hd : side d <;> cases he : side e
    · exact h d e (by intro hf; rw [he] at hf; cases hf)
    · exact sw34 a b c d e (h e d (by intro _; exact he))
    · exact h d e (by intro _; exact hd)
    · exact h d e (by intro _; exact hd)
  -- Sorting network for 5 elements (bubble sort passes):
  -- Even better: prove `∀ a b c d e, P a b c d e` by sorting with `s01/s12/s23/s34`?
  -- No, `s01` drops hypotheses about other elements unless carried! Better: `∀ (a b c d e), ...` directly:
  -- Just prove `P` when sorted: `s_ge a b ∧ s_ge b c ∧ s_ge c d ∧ s_ge d e → P a b c d e` (6 lines!),
  -- then bubble-sort via 4 tiny lemmas (`sort2`, `sort3`, `sort4`, `sort5`)!
  let ge (x y : Nat) : Prop := side y = true → side x = true
  have hS : ∀ a b c d e, ge a b → ge b c → ge c d → ge d e → P a b c d e := by
    intro a b c d e hab hbc hcd hde
    have ⟨h5, h1, h2, h3, h4, h0⟩ := hsorted a b c d e
    cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> cases hd : side d <;> cases he : side e
    · exact h0 ha hb hc hd he
    · exfalso; have := hde he; rw [hd] at this; cases this
    · exfalso; have := hcd hd; rw [hc] at this; cases this
    · exfalso; have := hcd hd; rw [hc] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exfalso; have := hab hb; rw [ha] at this; cases this
    · exact h1 ha hb hc hd he
    · exfalso; have := hde he; rw [hd] at this; cases this
    · exfalso; have := hcd hd; rw [hc] at this; cases this
    · exfalso; have := hcd hd; rw [hc] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exfalso; have := hbc hc; rw [hb] at this; cases this
    · exact h2 ha hb hc hd he
    · exfalso; have := hde he; rw [hd] at this; cases this
    · exfalso; have := hcd hd; rw [hc] at this; cases this
    · exfalso; have := hcd hd; rw [hc] at this; cases this
    · exact h3 ha hb hc hd he
    · exfalso; have := hde he; rw [hd] at this; cases this
    · exact h4 ha hb hc hd he
    · exact h5 ha hb hc hd he
  have hge_tr : ∀ x y, ge x y ∨ ge y x := fun x y => by
    dsimp only [ge]; cases side x <;> cases side y <;> simp
  have hge_trans : ∀ x y z, ge x y → ge y z → ge x z := fun _ _ _ h1 h2 h => h1 (h2 h)
  -- Insertion sort of 5 elements!
  -- Insert e into sorted (a, b, c, d):
  have ins5 : ∀ a b c d e, ge a b → ge b c → ge c d → P a b c d e := by
    intro a b c d e hab hbc hcd
    rcases hge_tr d e with hde | hed
    · exact hS a b c d e hab hbc hcd hde
    · apply sw34
      rcases hge_tr c e with hce | hec
      · exact hS a b c e d hab hbc hce hed
      · apply sw23
        rcases hge_tr b e with hbe | heb
        · exact hS a b e c d hab hbe hec hcd
        · apply sw12
          rcases hge_tr a e with hae | hea
          · exact hS a e b c d hae heb hbc hcd
          · apply sw01; exact hS e a b c d hea hab hbc hcd
  -- Insert d into sorted (a, b, c):
  have ins4 : ∀ a b c d e, ge a b → ge b c → P a b c d e := by
    intro a b c d e hab hbc
    rcases hge_tr c d with hcd | hdc
    · exact ins5 a b c d e hab hbc hcd
    · apply sw23
      rcases hge_tr b d with hbd | hdb
      · exact ins5 a b d c e hab hbd hdc
      · apply sw12
        rcases hge_tr a d with had | hda
        · exact ins5 a d b c e had hdb hbc
        · apply sw01; exact ins5 d a b c e hda hab hbc
  -- Insert c into sorted (a, b):
  have ins3 : ∀ a b c d e, ge a b → P a b c d e := by
    intro a b c d e hab
    rcases hge_tr b c with hbc | hcb
    · exact ins4 a b c d e hab hbc
    · apply sw12
      rcases hge_tr a c with hac | hca
      · exact ins4 a c b d e hac hcb
      · apply sw01; exact ins4 c a b d e hca hab
  -- Sort (x0, x1):
  rcases hge_tr x0 x1 with h01 | h10
  · exact ins3 x0 x1 x2 x3 x4 h01
  · exact sw01 x0 x1 x2 x3 x4 (ins3 x1 x0 x2 x3 x4 h10)

/-! ### Step 2E: Sum All 15 C_4 Terms & Full Bipartite Sign-Refinement Theorem! -/

private theorem finSum5_swap01 (M : Nat) (f : Nat → Nat → Nat → Nat → Nat → Int) :
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x1 x0 x2 x3 x4))))) =
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x1 x2 x3 x4))))) :=
  finSumInt_swap M M _

private theorem finSum5_swap12 (M : Nat) (f : Nat → Nat → Nat → Nat → Nat → Int) :
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x2 x1 x3 x4))))) =
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x1 x2 x3 x4))))) :=
  finSumInt_congr (fun _ _ => finSumInt_swap M M _)

private theorem finSum5_swap23 (M : Nat) (f : Nat → Nat → Nat → Nat → Nat → Int) :
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x1 x3 x2 x4))))) =
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x1 x2 x3 x4))))) :=
  finSumInt_congr (fun _ _ => finSumInt_congr (fun _ _ => finSumInt_swap M M _))

private theorem finSum5_swap34 (M : Nat) (f : Nat → Nat → Nat → Nat → Nat → Int) :
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x1 x2 x4 x3))))) =
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 => finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x1 x2 x3 x4))))) :=
  finSumInt_congr (fun _ _ => finSumInt_congr (fun _ _ => finSumInt_congr (fun _ _ => finSumInt_swap M M _)))

theorem finSum5_sum15C4Int (M : Nat) (W0 A : Nat → Nat → Int) :
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 =>
      finSumInt M (fun x3 => finSumInt M (fun x4 => sum15C4Int W0 A x0 x1 x2 x3 x4))))) =
    15 * quarticC4Int M W0 A := by
  let g := c4TermInt W0 A
  let S (f : Nat → Nat → Nat → Nat → Nat → Int) : Int :=
    finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 =>
      finSumInt M (fun x3 => finSumInt M (fun x4 => f x0 x1 x2 x3 x4)))))
  have hadd : ∀ f1 f2, S (fun x0 x1 x2 x3 x4 => f1 x0 x1 x2 x3 x4 + f2 x0 x1 x2 x3 x4) = S f1 + S f2 := by
    intro f1 f2; dsimp only [S]; simp only [finSumInt_add]
  have s01 : ∀ f, S (fun x0 x1 x2 x3 x4 => f x1 x0 x2 x3 x4) = S f := fun f => finSum5_swap01 M f
  have s12 : ∀ f, S (fun x0 x1 x2 x3 x4 => f x0 x2 x1 x3 x4) = S f := fun f => finSum5_swap12 M f
  have s23 : ∀ f, S (fun x0 x1 x2 x3 x4 => f x0 x1 x3 x2 x4) = S f := fun f => finSum5_swap23 M f
  have s34 : ∀ f, S (fun x0 x1 x2 x3 x4 => f x0 x1 x2 x4 x3) = S f := fun f => finSum5_swap34 M f
  have t2 : S (fun x0 x1 x2 x3 x4 => g x0 x1 x3 x2 x4) = S g := s23 g
  have t3 : S (fun x0 x1 x2 x3 x4 => g x0 x2 x1 x3 x4) = S g := s12 g
  have t4 : S (fun x0 x1 x2 x3 x4 => g x0 x1 x2 x4 x3) = S g := s34 g
  have t5 : S (fun x0 x1 x2 x3 x4 => g x0 x1 x4 x2 x3) = S g :=
    Eq.trans (s34 (fun x0 x1 x2 x3 x4 => g x0 x1 x3 x2 x4)) t2
  have t6 : S (fun x0 x1 x2 x3 x4 => g x0 x2 x1 x4 x3) = S g :=
    Eq.trans (s12 (fun x0 x1 x2 x3 x4 => g x0 x1 x2 x4 x3)) t4
  have t7 : S (fun x0 x1 x2 x3 x4 => g x0 x1 x3 x4 x2) = S g :=
    Eq.trans (s23 (fun x0 x1 x2 x3 x4 => g x0 x1 x2 x4 x3)) t4
  have t8 : S (fun x0 x1 x2 x3 x4 => g x0 x1 x4 x3 x2) = S g :=
    Eq.trans (s34 (fun x0 x1 x2 x3 x4 => g x0 x1 x3 x4 x2)) t7
  have t9 : S (fun x0 x1 x2 x3 x4 => g x0 x3 x1 x4 x2) = S g :=
    Eq.trans (s23 (fun x0 x1 x2 x3 x4 => g x0 x2 x1 x4 x3)) t6
  have t10 : S (fun x0 x1 x2 x3 x4 => g x0 x2 x3 x4 x1) = S g :=
    Eq.trans (s12 (fun x0 x1 x2 x3 x4 => g x0 x1 x3 x4 x2)) t7
  have t11 : S (fun x0 x1 x2 x3 x4 => g x0 x2 x4 x3 x1) = S g :=
    Eq.trans (s34 (fun x0 x1 x2 x3 x4 => g x0 x2 x3 x4 x1)) t10
  have t12 : S (fun x0 x1 x2 x3 x4 => g x0 x3 x2 x4 x1) = S g :=
    Eq.trans (s23 (fun x0 x1 x2 x3 x4 => g x0 x2 x3 x4 x1)) t10
  have t13 : S (fun x0 x1 x2 x3 x4 => g x1 x2 x3 x4 x0) = S g :=
    Eq.trans (s01 (fun x0 x1 x2 x3 x4 => g x0 x2 x3 x4 x1)) t10
  have t14 : S (fun x0 x1 x2 x3 x4 => g x1 x2 x4 x3 x0) = S g :=
    Eq.trans (s34 (fun x0 x1 x2 x3 x4 => g x1 x2 x3 x4 x0)) t13
  have t15 : S (fun x0 x1 x2 x3 x4 => g x1 x3 x2 x4 x0) = S g :=
    Eq.trans (s23 (fun x0 x1 x2 x3 x4 => g x1 x2 x3 x4 x0)) t13
  change S (sum15C4Int W0 A) = 15 * S g
  unfold sum15C4Int
  change S (fun x0 x1 x2 x3 x4 =>
    g x0 x1 x2 x3 x4 + g x0 x1 x3 x2 x4 + g x0 x2 x1 x3 x4 +
    g x0 x1 x2 x4 x3 + g x0 x1 x4 x2 x3 + g x0 x2 x1 x4 x3 +
    g x0 x1 x3 x4 x2 + g x0 x1 x4 x3 x2 + g x0 x3 x1 x4 x2 +
    g x0 x2 x3 x4 x1 + g x0 x2 x4 x3 x1 + g x0 x3 x2 x4 x1 +
    g x1 x2 x3 x4 x0 + g x1 x2 x4 x3 x0 + g x1 x3 x2 x4 x0) = 15 * S g
  simp only [hadd]
  rw [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
  omega

/-- MASTER BIPARTITE BALANCED SIGN-REFINEMENT THEOREM FOR K_5:
    `homK5Int (2 * M) (Wlift M W0 A) = 32 * homK5Int M W0 + 480 * quarticC4Int M W0 A`! -/
theorem bipartite_sign_refinement_k5 (M : Nat) (W0 A : Nat → Nat → Int) (side : Nat → Bool)
    (hW : ∀ x y, W0 x y = W0 y x) (hA : ∀ x y, A x y = A y x)
    (hBip : ∀ x y, side x = side y → A x y = 0) :
    homK5Int (2 * M) (Wlift M W0 A) = 32 * homK5Int M W0 + 480 * quarticC4Int M W0 A := by
  have hlift : ∀ x y, x < M → y < M → ∀ bx by_,
      Wlift M W0 A (if bx then x + M else x) (if by_ then y + M else y) =
      W0 x y + sgnB bx by_ * A x y := by
    intro x y hx hy bx by_
    unfold Wlift
    cases bx <;> cases by_ <;> simp [hx, hy, show ¬(x + M < M) by omega, show ¬(y + M < M) by omega,
      show ¬(M ≤ x) by omega, show ¬(M ≤ y) by omega, show M ≤ x + M by omega, show M ≤ y + M by omega]
  have push1 : ∀ (g : Bool → Nat → Int),
      boolSum (fun b => finSumInt M (fun x => g b x)) = finSumInt M (fun x => boolSum (fun b => g b x)) :=
    fun g => (finSumInt_boolSum M (fun x b => g b x)).symm
  have hstep :
      homK5Int (2 * M) (Wlift M W0 A) =
      finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 =>
        finSumInt M (fun x3 => finSumInt M (fun x4 => signAvg32 W0 A x0 x1 x2 x3 x4))))) := by
    unfold homK5Int
    rw [finSumInt_split_bool M]
    apply finSumInt_congr; intro x0 hx0
    have e1 : ∀ (b0 : Bool), finSumInt (2 * M) (fun u1 => finSumInt (2 * M) (fun u2 =>
        finSumInt (2 * M) (fun u3 => finSumInt (2 * M) (fun u4 =>
          prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) u1 u2 u3 u4)))) =
        finSumInt M (fun x1 => boolSum (fun b1 =>
          finSumInt (2 * M) (fun u2 => finSumInt (2 * M) (fun u3 => finSumInt (2 * M) (fun u4 =>
            prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) (if b1 then x1 + M else x1) u2 u3 u4))))) :=
      fun b0 => finSumInt_split_bool M _
    simp only [e1]; rw [push1]; apply finSumInt_congr; intro x1 hx1
    have e2 : ∀ (b0 b1 : Bool), finSumInt (2 * M) (fun u2 => finSumInt (2 * M) (fun u3 => finSumInt (2 * M) (fun u4 =>
          prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) (if b1 then x1 + M else x1) u2 u3 u4))) =
        finSumInt M (fun x2 => boolSum (fun b2 =>
          finSumInt (2 * M) (fun u3 => finSumInt (2 * M) (fun u4 =>
            prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) (if b1 then x1 + M else x1) (if b2 then x2 + M else x2) u3 u4)))) :=
      fun b0 b1 => finSumInt_split_bool M _
    simp only [e2, push1]; apply finSumInt_congr; intro x2 hx2
    have e3 : ∀ (b0 b1 b2 : Bool), finSumInt (2 * M) (fun u3 => finSumInt (2 * M) (fun u4 =>
          prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) (if b1 then x1 + M else x1) (if b2 then x2 + M else x2) u3 u4)) =
        finSumInt M (fun x3 => boolSum (fun b3 =>
          finSumInt (2 * M) (fun u4 =>
            prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) (if b1 then x1 + M else x1) (if b2 then x2 + M else x2) (if b3 then x3 + M else x3) u4))) :=
      fun b0 b1 b2 => finSumInt_split_bool M _
    simp only [e3, push1]; apply finSumInt_congr; intro x3 hx3
    have e4 : ∀ (b0 b1 b2 b3 : Bool), finSumInt (2 * M) (fun u4 =>
          prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) (if b1 then x1 + M else x1) (if b2 then x2 + M else x2) (if b3 then x3 + M else x3) u4) =
        finSumInt M (fun x4 => boolSum (fun b4 =>
          prod10Int (Wlift M W0 A) (if b0 then x0 + M else x0) (if b1 then x1 + M else x1) (if b2 then x2 + M else x2) (if b3 then x3 + M else x3) (if b4 then x4 + M else x4))) :=
      fun b0 b1 b2 b3 => finSumInt_split_bool M _
    simp only [e4, push1]; apply finSumInt_congr; intro x4 hx4
    unfold signAvg32
    congr 1; funext b0; congr 1; funext b1; congr 1; funext b2; congr 1; funext b3; congr 1; funext b4
    unfold prod10Int prod10Sign
    simp only [hlift _ _ hx0 hx1, hlift _ _ hx0 hx2, hlift _ _ hx0 hx3, hlift _ _ hx0 hx4,
               hlift _ _ hx1 hx2, hlift _ _ hx1 hx3, hlift _ _ hx1 hx4,
               hlift _ _ hx2 hx3, hlift _ _ hx2 hx4, hlift _ _ hx3 hx4]
  rw [hstep]
  have hpt : ∀ x0 x1 x2 x3 x4,
      signAvg32 W0 A x0 x1 x2 x3 x4 =
      32 * prod10Int W0 x0 x1 x2 x3 x4 + 32 * sum15C4Int W0 A x0 x1 x2 x3 x4 :=
    fun x0 x1 x2 x3 x4 => signAvg32_bipartite W0 A side hW hA hBip x0 x1 x2 x3 x4
  simp only [hpt, finSumInt_add, finSumInt_mul_left, finSum5_sum15C4Int]
  have hhom : finSumInt M (fun x0 => finSumInt M (fun x1 => finSumInt M (fun x2 =>
      finSumInt M (fun x3 => finSumInt M (prod10Int W0 x0 x1 x2 x3))))) = homK5Int M W0 := rfl
  rw [hhom]; omega


end ErdosC89b
