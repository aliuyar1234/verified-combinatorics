import RamseyMult.FiniteModel
/- Adapted from the pure Init proof by nütz (@cybergenesis621), revision
   a79071215ee6698489da598fcafd4ebf7d978997. See RESULTS.md for attribution. -/
namespace ErdosC89b
/-! ## Section 4: 512-Part Graphon Data, SWAR Bitmasks, Butterfly Rows & V_0 Gauge -/

inductive Tree256 (α : Type) where
  | leaf (v : α)
  | node (l r : Tree256 α)

def Tree256.get {α : Type} : Tree256 α → Nat → Nat → α
  | .leaf v, _, _ => v
  | .node l _, 0, _ => l.get 0 0
  | .node l r, k + 1, idx =>
    if (idx >>> k) &&& 1 == 0 then l.get k idx else r.get k idx

def tget {α : Type} (t : Tree256 α) (i : Nat) : α := t.get 8 i

/-! ### Core Constants & Bit Operations -/

def PIN_H : Nat := 10513395066818275147826100799711769550310436362030798385808594331071048783742
def PIN_F : Nat := 113299068871412234784801180163379913387740185564219921975932157778020270080
def ALL256 : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935
def PIN_B : Nat := ALL256 ^^^ PIN_H ^^^ PIN_F

def P_NUM : Nat := 123
def D_DEN : Nat := 188
def A_AMP : Nat := 65

def SW_M1 : Nat := 38597363079105398474523661669562635951089994888546854679819194669304376546645
def SW_M2 : Nat := 23158417847463239084714197001737581570653996933128112807891516801582625927987
def SW_M4 : Nat := 6811299366900952671974763824040465167839410862684739061144563765171360567055
def SW_M8 : Nat := 450552876409790643671482431940419874915447411150352389258589821042463539455
def SW_M16 : Nat := 1766820105243087041267848467410591083712559083657179364930612997358944255
def SW_M32 : Nat := 26959946660873538060741835960174461801791452538186943042387869433855
def SW_M64 : Nat := 6277101735386680763495507056286727952657427581105975853055
def SW_M128 : Nat := 340282366920938463463374607431768211455

def bitAt (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1
def hBit (z : Nat) : Bool := bitAt PIN_H z
def fBit (z : Nat) : Bool := bitAt PIN_F z
def bBit (z : Nat) : Bool := bitAt PIN_B z

theorem bitAt_eq_testBit (m i : Nat) : bitAt m i = m.testBit i := by
  unfold bitAt
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  cases h : (m / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hk : k = 0 := by omega
    subst hk; rfl

theorem bitAt_and (a b i : Nat) : bitAt (a &&& b) i = (bitAt a i && bitAt b i) := by
  simp only [bitAt_eq_testBit, Nat.testBit_and]

theorem bitAt_or (a b i : Nat) : bitAt (a ||| b) i = (bitAt a i || bitAt b i) := by
  simp only [bitAt_eq_testBit, Nat.testBit_or]

theorem bitAt_xor (a b i : Nat) : bitAt (a ^^^ b) i = (bitAt a i != bitAt b i) := by
  simp only [bitAt_eq_testBit, Nat.testBit_xor]

theorem bitAt_zero (i : Nat) : bitAt 0 i = false := by
  simp only [bitAt_eq_testBit, Nat.zero_testBit]

theorem land_lt_pow_left {a b k : Nat} (ha : a < 2 ^ k) : a &&& b < 2 ^ k :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem land_lt_pow_right {a b k : Nat} (hb : b < 2 ^ k) : a &&& b < 2 ^ k :=
  Nat.lt_of_le_of_lt Nat.and_le_right hb

theorem lor_lt_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a ||| b < 2 ^ k :=
  Nat.or_lt_two_pow ha hb

theorem lxor_lt_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a ^^^ b < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

/-! ### Milestone 3A: Exact SWAR `pop256_eq` Proof (Pure Init!) -/

def pop256 (x : Nat) : Nat :=
  let x := (x &&& SW_M1) + ((x >>> 1) &&& SW_M1)
  let x := (x &&& SW_M2) + ((x >>> 2) &&& SW_M2)
  let x := (x &&& SW_M4) + ((x >>> 4) &&& SW_M4)
  let x := (x &&& SW_M8) + ((x >>> 8) &&& SW_M8)
  let x := (x &&& SW_M16) + ((x >>> 16) &&& SW_M16)
  let x := (x &&& SW_M32) + ((x >>> 32) &&& SW_M32)
  let x := (x &&& SW_M64) + ((x >>> 64) &&& SW_M64)
  (x &&& SW_M128) + (x >>> 128)

private def swMask (w : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => swMask w m * (2 ^ (2 * w)) + (2 ^ w - 1)

private def digitSum (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => x % b + digitSum b m (x / b)

private def allDigitsLe (b B : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | m + 1, x => x % b ≤ B ∧ allDigitsLe b B m (x / b)

private theorem nat_pow_pos (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

private theorem testBit_mul_two_pow_add (q r k i : Nat) (hr : r < 2 ^ k) :
    (q * 2 ^ k + r).testBit i = if i < k then r.testBit i else q.testBit (i - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (q * 2 ^ k + r) / 2 ^ i = q * 2 ^ (k - i) + r / 2 ^ i := by
      rw [hsplit, ← Nat.mul_assoc, Nat.mul_right_comm q (2 ^ i) (2 ^ (k - i)),
          Nat.mul_comm (q * 2 ^ (k - i)) (2 ^ i), Nat.mul_add_div (nat_pow_pos i)]
    have heven : ∃ t, k - i = t + 1 := ⟨k - i - 1, by omega⟩
    rcases heven with ⟨t, ht⟩
    have hmod : (q * 2 ^ (k - i) + r / 2 ^ i) % 2 = (r / 2 ^ i) % 2 := by
      rw [ht, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ t) 2, Nat.mul_add_mod]
    rw [hdiv, hmod]
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (q * 2 ^ k + r) / 2 ^ i = q / 2 ^ (i - k) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.mul_comm q (2 ^ k),
          Nat.mul_add_div (nat_pow_pos k), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hdiv]

private theorem land_swMask_succ (w m x : Nat) :
    x &&& swMask w (m + 1) = (x / 2 ^ (2 * w) &&& swMask w m) * 2 ^ (2 * w) + x % 2 ^ w := by
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos := nat_pow_pos w
    omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt x (nat_pow_pos w)) (Nat.pow_le_pow_right (by omega) (by omega))
  apply Nat.eq_of_testBit_eq; intro i
  rw [swMask, Nat.testBit_and, testBit_mul_two_pow_add _ _ (2 * w) i h1,
      testBit_mul_two_pow_add _ _ (2 * w) i h2]
  by_cases hi : i < 2 * w
  · simp only [hi, ↓reduceIte, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    by_cases hw : i < w
    · simp [hw]
    · simp [hw]
  · simp only [hi, ↓reduceIte, Nat.testBit_and, Nat.testBit_div_two_pow]
    have hadd : i - 2 * w + 2 * w = i := by omega
    rw [hadd]

private theorem swar_step (w B m : Nat) (hB : 2 * B < 2 ^ (2 * w)) :
    ∀ x, allDigitsLe (2 ^ w) B (2 * m) x →
      let y := (x &&& swMask w m) + ((x >>> w) &&& swMask w m)
      digitSum (2 ^ (2 * w)) m y = digitSum (2 ^ w) (2 * m) x ∧
      allDigitsLe (2 ^ (2 * w)) (2 * B) m y ∧
      y < 2 ^ (2 * m * w) := by
  induction m with
  | zero =>
    intro x _
    simp [swMask, digitSum, allDigitsLe]
  | succ m ih =>
    intro x hall
    have hx_split : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
    have hpos2W := nat_pow_pos (2 * w)
    have hd0 : x % 2 ^ w ≤ B := by
      have h' : allDigitsLe (2 ^ w) B (2 * m + 1 + 1) x := hall
      exact h'.1
    have hd1 : (x / 2 ^ w) % 2 ^ w ≤ B := by
      have h' : allDigitsLe (2 ^ w) B (2 * m + 1 + 1) x := hall
      exact h'.2.1
    have hall_q : allDigitsLe (2 ^ w) B (2 * m) (x / 2 ^ (2 * w)) := by
      have h' : allDigitsLe (2 ^ w) B (2 * m + 1 + 1) x := hall
      have hq : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by rw [Nat.div_div_eq_div_mul, ← hx_split]
      rw [← hq]; exact h'.2.2
    have hlow_lt : x % 2 ^ w + (x / 2 ^ w) % 2 ^ w < 2 ^ (2 * w) := by omega
    have hshift_div : (x >>> w) / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hshift_mod : (x >>> w) % 2 ^ w = (x / 2 ^ w) % 2 ^ w := by
      rw [Nat.shiftRight_eq_div_pow]
    let q := x / 2 ^ (2 * w)
    let yq := (q &&& swMask w m) + ((q >>> w) &&& swMask w m)
    let low := x % 2 ^ w + (x / 2 ^ w) % 2 ^ w
    have hy_eq : (x &&& swMask w (m + 1)) + ((x >>> w) &&& swMask w (m + 1)) =
        yq * 2 ^ (2 * w) + low := by
      rw [land_swMask_succ, land_swMask_succ, hshift_div, hshift_mod]
      dsimp only [yq, q, low]
      rw [Nat.add_mul]; omega
    have hy_mod : (yq * 2 ^ (2 * w) + low) % 2 ^ (2 * w) = low := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_lt]
    have hy_div : (yq * 2 ^ (2 * w) + low) / 2 ^ (2 * w) = yq := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos2W, Nat.div_eq_of_lt hlow_lt, Nat.add_zero]
    have ⟨ih_sum, ih_le, ih_lt⟩ := ih q hall_q
    dsimp only
    rw [hy_eq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [digitSum, hy_mod, hy_div]
      have hdsum : digitSum (2 ^ w) (2 * (m + 1)) x = low + digitSum (2 ^ w) (2 * m) q := by
        change digitSum (2 ^ w) (2 * m + 1 + 1) x = low + digitSum (2 ^ w) (2 * m) q
        simp only [digitSum]
        have hq : x / 2 ^ w / 2 ^ w = q := by dsimp only [q]; rw [Nat.div_div_eq_div_mul, ← hx_split]
        rw [hq]; dsimp only [low]; omega
      rw [hdsum]; dsimp only [yq]; rw [ih_sum]
    · simp only [allDigitsLe, hy_mod, hy_div]
      exact ⟨by dsimp only [low]; omega, ih_le⟩
    · have hexp : 2 * (m + 1) * w = 2 * m * w + 2 * w := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      rw [hexp, Nat.pow_add]
      have h1 : (yq + 1) * 2 ^ (2 * w) ≤ 2 ^ (2 * m * w) * 2 ^ (2 * w) :=
        Nat.mul_le_mul_right _ ih_lt
      rw [Nat.succ_mul] at h1
      omega

private theorem allDigitsLe_bin (m : Nat) : ∀ x, allDigitsLe 2 1 m x := by
  induction m with
  | zero => intro _; trivial
  | succ m ih =>
    intro x
    exact ⟨Nat.le_of_lt_succ (Nat.mod_lt x (by omega)), ih (x / 2)⟩

private theorem digitSum_bin_eq_finSum (m : Nat) :
    ∀ x, digitSum 2 m x = finSum m (fun i => if bitAt x i then 1 else 0) := by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro x
    rw [digitSum, finSum_succ_shift, ih (x / 2)]
    congr 1
    · unfold bitAt; rw [Nat.shiftRight_zero, Nat.and_one_is_mod]
      cases h : x % 2 with
      | zero => rfl
      | succ k =>
        have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
        have : k = 0 := by omega
        subst this; rfl
    · apply finSum_congr; intro i _
      unfold bitAt
      have hsh : (x / 2) >>> i = x >>> (i + 1) := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hsh]

set_option maxRecDepth 4096 in
theorem pop256_eq (x : Nat) :
    pop256 x = finSum 256 (fun i => if bitAt x i then 1 else 0) := by
  have hm1 : swMask 1 128 = SW_M1 := rfl
  have hm2 : swMask 2 64 = SW_M2 := rfl
  have hm4 : swMask 4 32 = SW_M4 := rfl
  have hm8 : swMask 8 16 = SW_M8 := rfl
  have hm16 : swMask 16 8 = SW_M16 := rfl
  have hm32 : swMask 32 4 = SW_M32 := rfl
  have hm64 : swMask 64 2 = SW_M64 := rfl
  have h1 := swar_step 1 1 128 (by decide) x (allDigitsLe_bin 256 x)
  let x1 := (x &&& swMask 1 128) + ((x >>> 1) &&& swMask 1 128)
  have h2 := swar_step 2 2 64 (by decide) x1 h1.2.1
  let x2 := (x1 &&& swMask 2 64) + ((x1 >>> 2) &&& swMask 2 64)
  have h3 := swar_step 4 4 32 (by decide) x2 h2.2.1
  let x3 := (x2 &&& swMask 4 32) + ((x2 >>> 4) &&& swMask 4 32)
  have h4 := swar_step 8 8 16 (by decide) x3 h3.2.1
  let x4 := (x3 &&& swMask 8 16) + ((x3 >>> 8) &&& swMask 8 16)
  have h5 := swar_step 16 16 8 (by decide) x4 h4.2.1
  let x5 := (x4 &&& swMask 16 8) + ((x4 >>> 16) &&& swMask 16 8)
  have h6 := swar_step 32 32 4 (by decide) x5 h5.2.1
  let x6 := (x5 &&& swMask 32 4) + ((x5 >>> 32) &&& swMask 32 4)
  have h7 := swar_step 64 64 2 (by decide) x6 h6.2.1
  let x7 := (x6 &&& swMask 64 2) + ((x6 >>> 64) &&& swMask 64 2)
  have hpop : pop256 x = (x7 &&& SW_M128) + (x7 >>> 128) := by
    unfold pop256; dsimp only [x7, x6, x5, x4, x3, x2, x1]
    rw [hm1, hm2, hm4, hm8, hm16, hm32, hm64]
  have hlt7 : x7 < 2 ^ 256 := h7.2.2
  have hfinal : (x7 &&& SW_M128) + (x7 >>> 128) = digitSum (2 ^ 128) 2 x7 := by
    have hm128 : SW_M128 = 2 ^ 128 - 1 := rfl
    rw [hm128, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    simp only [digitSum, Nat.add_zero]
    have hdiv_lt : x7 / 2 ^ 128 < 2 ^ 128 := by
      have : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
      rw [Nat.div_lt_iff_lt_mul (nat_pow_pos 128), ← this]; exact hlt7
    rw [Nat.mod_eq_of_lt hdiv_lt]
  have hchain : digitSum (2 ^ 128) 2 x7 = digitSum 2 256 x := by
    rw [h7.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1]
  rw [hpop, hfinal, hchain, digitSum_bin_eq_finSum]

/-! ### Milestone 3B: Exact `foldMask256_eq` Proof -/

def foldMaskAux (f : Nat → Nat → Nat) (m : Nat) : Nat → Nat → Nat → Nat
  | 0, base, acc => if m == 0 then acc else f base acc
  | k + 1, base, acc =>
    if m == 0 then acc
    else
      let half := 1 <<< k
      let lo := m &&& ((1 <<< half) - 1)
      let hi := m >>> half
      let acc1 := if lo == 0 then acc else foldMaskAux f lo k base acc
      if hi == 0 then acc1 else foldMaskAux f hi k (base + half) acc1

def foldMask256 (m : Nat) (f : Nat → Nat → Nat) (acc : Nat) : Nat :=
  foldMaskAux f m 8 0 acc

theorem foldMaskAux_eq (g : Nat → Nat) :
    ∀ k m base acc, m < 2 ^ (2 ^ k) →
      foldMaskAux (fun c a => a + g c) m k base acc =
      acc + finSum (2 ^ k) (fun i => if bitAt m i then g (base + i) else 0) := by
  intro k
  induction k with
  | zero =>
    intro m base acc hm
    simp only [foldMaskAux, Nat.pow_zero, finSum, Nat.zero_add]
    by_cases hm0 : m = 0
    · subst hm0; simp [bitAt_zero]
    · have hm1 : m = 1 := by omega
      subst hm1; rfl
  | succ k ih =>
    intro m base acc hm
    simp only [foldMaskAux]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte, bitAt_zero, Bool.false_eq_true, finSum_zero, Nat.add_zero]
    · have hne : (m == 0) = false := beq_false_of_ne hm0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hhalf : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hpow_half : 1 <<< (2 ^ k) = 2 ^ (2 ^ k) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      let lo := m &&& (2 ^ (2 ^ k) - 1)
      let hi := m >>> (2 ^ k)
      have hlo_eq : m &&& ((1 <<< (1 <<< k)) - 1) = lo := by simp only [hhalf, hpow_half, lo]
      have hhi_eq : m >>> (1 <<< k) = hi := by simp only [hhalf, hi]
      have hlo_lt : lo < 2 ^ (2 ^ k) := by
        dsimp only [lo]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt m (nat_pow_pos _)
      have hhi_lt : hi < 2 ^ (2 ^ k) := by
        dsimp only [hi]; rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (nat_pow_pos _), ← Nat.pow_add, ← hpow_succ]
        exact hm
      have hlo_bit : ∀ i < 2 ^ k, bitAt lo i = bitAt m i := by
        intro i hi_lt; dsimp only [lo]
        rw [Nat.and_two_pow_sub_one_eq_mod, bitAt_eq_testBit, bitAt_eq_testBit, Nat.testBit_mod_two_pow]
        simp [hi_lt]
      have hhi_bit : ∀ i < 2 ^ k, bitAt hi i = bitAt m (2 ^ k + i) := by
        intro i _; dsimp only [hi]
        rw [Nat.shiftRight_eq_div_pow, bitAt_eq_testBit, bitAt_eq_testBit, Nat.testBit_div_two_pow]
        congr 1; omega
      have hsum_split :
          finSum (2 ^ (k + 1)) (fun i => if bitAt m i then g (base + i) else 0) =
          finSum (2 ^ k) (fun i => if bitAt lo i then g (base + i) else 0) +
          finSum (2 ^ k) (fun i => if bitAt hi i then g (base + 2 ^ k + i) else 0) := by
        rw [hpow_succ, finSum_split_add]
        congr 1
        · apply finSum_congr; intro i hi_lt; rw [hlo_bit i hi_lt]
        · apply finSum_congr; intro i hi_lt; rw [hhi_bit i hi_lt, Nat.add_assoc]
      rw [hlo_eq, hhi_eq, hhalf, hsum_split]
      have hacc1 : (if (lo == 0) = true then acc else foldMaskAux (fun c a => a + g c) lo k base acc) =
          acc + finSum (2 ^ k) (fun i => if bitAt lo i then g (base + i) else 0) := by
        by_cases hlo0 : lo = 0
        · rw [hlo0]; simp [bitAt_zero, finSum_zero]
        · simp only [beq_false_of_ne hlo0, Bool.false_eq_true, ↓reduceIte]
          exact ih lo base acc hlo_lt
      rw [hacc1]
      by_cases hhi0 : hi = 0
      · rw [hhi0]; simp [bitAt_zero, finSum_zero]
      · simp only [beq_false_of_ne hhi0, Bool.false_eq_true, ↓reduceIte]
        rw [ih hi (base + 2 ^ k) _ hhi_lt]; omega

theorem foldMask256_eq (m : Nat) (hm : m < 2 ^ 256) (g : Nat → Nat) :
    foldMask256 m (fun c acc => acc + g c) 0 =
    finSum 256 (fun c => if bitAt m c then g c else 0) := by
  unfold foldMask256
  have h := foldMaskAux_eq g 8 m 0 0 hm
  simp only [Nat.zero_add] at h
  exact h

/-! ### Milestone 3C: Butterfly `permMask` Row-Mask Equivalence -/

def xorSwapStep (s mask m : Nat) : Nat :=
  ((m &&& mask) <<< s) ||| ((m >>> s) &&& mask)

def permMask (x m : Nat) : Nat :=
  let m := if bitAt x 0 then xorSwapStep 1 SW_M1 m else m
  let m := if bitAt x 1 then xorSwapStep 2 SW_M2 m else m
  let m := if bitAt x 2 then xorSwapStep 4 SW_M4 m else m
  let m := if bitAt x 3 then xorSwapStep 8 SW_M8 m else m
  let m := if bitAt x 4 then xorSwapStep 16 SW_M16 m else m
  let m := if bitAt x 5 then xorSwapStep 32 SW_M32 m else m
  let m := if bitAt x 6 then xorSwapStep 64 SW_M64 m else m
  if bitAt x 7 then xorSwapStep 128 SW_M128 m else m

private theorem xorSwapStep_lt (s mask m : Nat)
    (hmask : mask < 2 ^ (256 - s)) (hs : s ≤ 256) :
    xorSwapStep s mask m < 2 ^ 256 := by
  unfold xorSwapStep
  apply lor_lt_pow
  · rw [Nat.shiftLeft_eq]
    have h1 : m &&& mask < 2 ^ (256 - s) := land_lt_pow_right hmask
    have h2 : (m &&& mask) * 2 ^ s < 2 ^ (256 - s) * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right h1 (nat_pow_pos s)
    rw [← Nat.pow_add, show (256 - s) + s = 256 by omega] at h2
    exact h2
  · exact land_lt_pow_right (Nat.lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem bitAt_xorSwapStep (k mask m y : Nat) (hk : k < 8) (hy : y < 256)
    (hmask_bit : ∀ z < 256, bitAt mask z = !bitAt z k) :
    bitAt (xorSwapStep (1 <<< k) mask m) y = bitAt m (y ^^^ (1 <<< k)) := by
  let s := 1 <<< k
  unfold xorSwapStep
  rw [bitAt_or, bitAt_and, bitAt_eq_testBit ((m &&& mask) <<< s), Nat.testBit_shiftLeft,
      Nat.testBit_and, ← bitAt_eq_testBit, ← bitAt_eq_testBit,
      bitAt_eq_testBit (m >>> s), Nat.testBit_shiftRight, ← bitAt_eq_testBit]
  have hcheck : checkPow2 (fun a => checkPow2 (fun b =>
      let sb := 1 <<< b
      let xb := a ^^^ sb
      if bitAt a b then
        (sb ≤ a) && (xb == a - sb) && (!bitAt (a - sb) b)
      else
        (xb == a + sb) && (!(sb ≤ a) || bitAt (a - sb) b)) 3 0) 8 0 = true := rfl
  have hprop := checkPow2_true _ 3 0 (check256_true _ hcheck y hy) k hk
  simp only [Nat.zero_add] at hprop
  cases hyk : bitAt y k with
  | true =>
    simp only [hyk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hprop
    have ⟨⟨hle, hxeq⟩, hsub⟩ := hprop
    have hmy : bitAt mask y = false := by rw [hmask_bit y hy, hyk]; rfl
    have hsub_lt : y - (1 <<< k) < 256 := Nat.lt_of_le_of_lt (Nat.sub_le y _) hy
    have hms : bitAt mask (y - (1 <<< k)) = true := by rw [hmask_bit (y - (1 <<< k)) hsub_lt, hsub]; rfl
    dsimp only [s]; rw [hxeq]; simp [hle, hmy, hms]
  | false =>
    simp only [hyk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hprop
    have ⟨hxeq, hsub⟩ := hprop
    have hmy : bitAt mask y = true := by rw [hmask_bit y hy, hyk]; rfl
    dsimp only [s]; rw [hxeq]
    by_cases hle : 1 <<< k ≤ y
    · have hsubt : bitAt (y - (1 <<< k)) k = true := by
        rcases hsub with hnot | ht
        · exact absurd hle hnot
        · exact ht
      have hsub_lt : y - (1 <<< k) < 256 := Nat.lt_of_le_of_lt (Nat.sub_le y _) hy
      have hms : bitAt mask (y - (1 <<< k)) = false := by rw [hmask_bit (y - (1 <<< k)) hsub_lt, hsubt]; rfl
      simp [hle, hmy, hms, Nat.add_comm]
    · simp [hle, hmy, Nat.add_comm]

theorem permMask_spec (x m : Nat) (hx : x < 256) (hm : m < 2 ^ 256) :
    permMask x m < 2 ^ 256 ∧ ∀ y < 256, bitAt (permMask x m) y = bitAt m (x ^^^ y) := by
  have hb0 : ∀ z < 256, bitAt SW_M1 z = !bitAt z 0 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M1 z == !bitAt z 0) rfl z hz; exact beq_iff_eq.mp h
  have hb1 : ∀ z < 256, bitAt SW_M2 z = !bitAt z 1 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M2 z == !bitAt z 1) rfl z hz; exact beq_iff_eq.mp h
  have hb2 : ∀ z < 256, bitAt SW_M4 z = !bitAt z 2 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M4 z == !bitAt z 2) rfl z hz; exact beq_iff_eq.mp h
  have hb3 : ∀ z < 256, bitAt SW_M8 z = !bitAt z 3 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M8 z == !bitAt z 3) rfl z hz; exact beq_iff_eq.mp h
  have hb4 : ∀ z < 256, bitAt SW_M16 z = !bitAt z 4 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M16 z == !bitAt z 4) rfl z hz; exact beq_iff_eq.mp h
  have hb5 : ∀ z < 256, bitAt SW_M32 z = !bitAt z 5 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M32 z == !bitAt z 5) rfl z hz; exact beq_iff_eq.mp h
  have hb6 : ∀ z < 256, bitAt SW_M64 z = !bitAt z 6 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M64 z == !bitAt z 6) rfl z hz; exact beq_iff_eq.mp h
  have hb7 : ∀ z < 256, bitAt SW_M128 z = !bitAt z 7 := fun z hz => by
    have h := check256_true (fun z => bitAt SW_M128 z == !bitAt z 7) rfl z hz; exact beq_iff_eq.mp h
  have step : ∀ (k mask : Nat) (hk : k < 8) (hlt_m : mask < 2 ^ (256 - (1 <<< k)))
      (hmb : ∀ z < 256, bitAt mask z = !bitAt z k)
      (acc : Nat) (hacc : acc < 2 ^ 256),
      let acc' := if bitAt x k then xorSwapStep (1 <<< k) mask acc else acc
      acc' < 2 ^ 256 ∧ ∀ y < 256, bitAt acc' y = bitAt acc (y ^^^ (if bitAt x k then 1 <<< k else 0)) := by
    intro k mask hk hlt_m hmb acc hacc
    have hs_le : 1 <<< k ≤ 256 := by
      have h := checkPow2_true (fun b => decide (1 <<< b ≤ 256)) 3 0 rfl k hk
      simpa using h
    cases hxk : bitAt x k with
    | false => exact ⟨hacc, fun y _ => by simp⟩
    | true =>
      refine ⟨xorSwapStep_lt (1 <<< k) mask acc hlt_m hs_le, fun y hy => ?_⟩
      exact bitAt_xorSwapStep k mask acc y hk hy hmb
  have s0 := step 0 SW_M1 (by omega) (by decide) hb0 m hm
  let m0 := if bitAt x 0 then xorSwapStep 1 SW_M1 m else m
  have s1 := step 1 SW_M2 (by omega) (by decide) hb1 m0 s0.1
  let m1 := if bitAt x 1 then xorSwapStep 2 SW_M2 m0 else m0
  have s2 := step 2 SW_M4 (by omega) (by decide) hb2 m1 s1.1
  let m2 := if bitAt x 2 then xorSwapStep 4 SW_M4 m1 else m1
  have s3 := step 3 SW_M8 (by omega) (by decide) hb3 m2 s2.1
  let m3 := if bitAt x 3 then xorSwapStep 8 SW_M8 m2 else m2
  have s4 := step 4 SW_M16 (by omega) (by decide) hb4 m3 s3.1
  let m4 := if bitAt x 4 then xorSwapStep 16 SW_M16 m3 else m3
  have s5 := step 5 SW_M32 (by omega) (by decide) hb5 m4 s4.1
  let m5 := if bitAt x 5 then xorSwapStep 32 SW_M32 m4 else m4
  have s6 := step 6 SW_M64 (by omega) (by decide) hb6 m5 s5.1
  let m6 := if bitAt x 6 then xorSwapStep 64 SW_M64 m5 else m5
  have s7 := step 7 SW_M128 (by omega) (by decide) hb7 m6 s6.1
  have hdecom : ∀ a < 256,
      a = (if bitAt a 0 then 1 else 0) ^^^ (if bitAt a 1 then 2 else 0) ^^^
          (if bitAt a 2 then 4 else 0) ^^^ (if bitAt a 3 then 8 else 0) ^^^
          (if bitAt a 4 then 16 else 0) ^^^ (if bitAt a 5 then 32 else 0) ^^^
          (if bitAt a 6 then 64 else 0) ^^^ (if bitAt a 7 then 128 else 0) := fun a ha => by
    have h := check256_true (fun a => a ==
      ((if bitAt a 0 then 1 else 0) ^^^ (if bitAt a 1 then 2 else 0) ^^^
       (if bitAt a 2 then 4 else 0) ^^^ (if bitAt a 3 then 8 else 0) ^^^
       (if bitAt a 4 then 16 else 0) ^^^ (if bitAt a 5 then 32 else 0) ^^^
       (if bitAt a 6 then 64 else 0) ^^^ (if bitAt a 7 then 128 else 0))) rfl a ha
    exact beq_iff_eq.mp h
  refine ⟨s7.1, fun y hy => ?_⟩
  have hlt1 : ∀ a b : Nat, a < 256 → b < 256 → a ^^^ b < 256 := fun a b ha hb => lxor_lt_pow (k := 8) ha hb
  have h7 : y ^^^ (if bitAt x 7 then 128 else 0) < 256 := hlt1 _ _ hy (by split <;> omega)
  have h6 : y ^^^ (if bitAt x 7 then 128 else 0) ^^^ (if bitAt x 6 then 64 else 0) < 256 := hlt1 _ _ h7 (by split <;> omega)
  have h5 : y ^^^ (if bitAt x 7 then 128 else 0) ^^^ (if bitAt x 6 then 64 else 0) ^^^ (if bitAt x 5 then 32 else 0) < 256 := hlt1 _ _ h6 (by split <;> omega)
  have h4 : y ^^^ (if bitAt x 7 then 128 else 0) ^^^ (if bitAt x 6 then 64 else 0) ^^^ (if bitAt x 5 then 32 else 0) ^^^ (if bitAt x 4 then 16 else 0) < 256 := hlt1 _ _ h5 (by split <;> omega)
  have h3 : y ^^^ (if bitAt x 7 then 128 else 0) ^^^ (if bitAt x 6 then 64 else 0) ^^^ (if bitAt x 5 then 32 else 0) ^^^ (if bitAt x 4 then 16 else 0) ^^^ (if bitAt x 3 then 8 else 0) < 256 := hlt1 _ _ h4 (by split <;> omega)
  have h2 : y ^^^ (if bitAt x 7 then 128 else 0) ^^^ (if bitAt x 6 then 64 else 0) ^^^ (if bitAt x 5 then 32 else 0) ^^^ (if bitAt x 4 then 16 else 0) ^^^ (if bitAt x 3 then 8 else 0) ^^^ (if bitAt x 2 then 4 else 0) < 256 := hlt1 _ _ h3 (by split <;> omega)
  have h1 : y ^^^ (if bitAt x 7 then 128 else 0) ^^^ (if bitAt x 6 then 64 else 0) ^^^ (if bitAt x 5 then 32 else 0) ^^^ (if bitAt x 4 then 16 else 0) ^^^ (if bitAt x 3 then 8 else 0) ^^^ (if bitAt x 2 then 4 else 0) ^^^ (if bitAt x 1 then 2 else 0) < 256 := hlt1 _ _ h2 (by split <;> omega)
  unfold permMask
  change bitAt (if bitAt x 7 then xorSwapStep (1 <<< 7) SW_M128 m6 else m6) y = bitAt m (x ^^^ y)
  have e7 : m6 = if bitAt x 6 then xorSwapStep (1 <<< 6) SW_M64 m5 else m5 := rfl
  have e6 : m5 = if bitAt x 5 then xorSwapStep (1 <<< 5) SW_M32 m4 else m4 := rfl
  have e5 : m4 = if bitAt x 4 then xorSwapStep (1 <<< 4) SW_M16 m3 else m3 := rfl
  have e4 : m3 = if bitAt x 3 then xorSwapStep (1 <<< 3) SW_M8 m2 else m2 := rfl
  have e3 : m2 = if bitAt x 2 then xorSwapStep (1 <<< 2) SW_M4 m1 else m1 := rfl
  have e2 : m1 = if bitAt x 1 then xorSwapStep (1 <<< 1) SW_M2 m0 else m0 := rfl
  have e1 : m0 = if bitAt x 0 then xorSwapStep (1 <<< 0) SW_M1 m else m := rfl
  have p7 := s7.2 y hy
  have p6 := s6.2 _ h7
  have p5 := s5.2 _ h6
  have p4 := s4.2 _ h5
  have p3 := s3.2 _ h4
  have p2 := s2.2 _ h3
  have p1 := s1.2 _ h2
  have p0 := s0.2 _ h1
  rw [p7]; change bitAt m6 (y ^^^ if bitAt x 7 then 128 else 0) = _
  rw [e7, p6]; change bitAt m5 ((y ^^^ if bitAt x 7 then 128 else 0) ^^^ if bitAt x 6 then 64 else 0) = _
  rw [e6, p5]; change bitAt m4 (((y ^^^ if bitAt x 7 then 128 else 0) ^^^ if bitAt x 6 then 64 else 0) ^^^ if bitAt x 5 then 32 else 0) = _
  rw [e5, p4]; change bitAt m3 ((((y ^^^ if bitAt x 7 then 128 else 0) ^^^ if bitAt x 6 then 64 else 0) ^^^ if bitAt x 5 then 32 else 0) ^^^ if bitAt x 4 then 16 else 0) = _
  rw [e4, p3]; change bitAt m2 (((((y ^^^ if bitAt x 7 then 128 else 0) ^^^ if bitAt x 6 then 64 else 0) ^^^ if bitAt x 5 then 32 else 0) ^^^ if bitAt x 4 then 16 else 0) ^^^ if bitAt x 3 then 8 else 0) = _
  rw [e3, p2]; change bitAt m1 ((((((y ^^^ if bitAt x 7 then 128 else 0) ^^^ if bitAt x 6 then 64 else 0) ^^^ if bitAt x 5 then 32 else 0) ^^^ if bitAt x 4 then 16 else 0) ^^^ if bitAt x 3 then 8 else 0) ^^^ if bitAt x 2 then 4 else 0) = _
  rw [e2, p1]; change bitAt m0 (((((((y ^^^ if bitAt x 7 then 128 else 0) ^^^ if bitAt x 6 then 64 else 0) ^^^ if bitAt x 5 then 32 else 0) ^^^ if bitAt x 4 then 16 else 0) ^^^ if bitAt x 3 then 8 else 0) ^^^ if bitAt x 2 then 4 else 0) ^^^ if bitAt x 1 then 2 else 0) = _
  rw [e1, p0]; change bitAt m ((((((((y ^^^ if bitAt x 7 then 128 else 0) ^^^ if bitAt x 6 then 64 else 0) ^^^ if bitAt x 5 then 32 else 0) ^^^ if bitAt x 4 then 16 else 0) ^^^ if bitAt x 3 then 8 else 0) ^^^ if bitAt x 2 then 4 else 0) ^^^ if bitAt x 1 then 2 else 0) ^^^ if bitAt x 0 then 1 else 0) = _
  congr 1
  have hc : ∀ a b c d e f g h i : Nat,
      ((((((((i ^^^ h) ^^^ g) ^^^ f) ^^^ e) ^^^ d) ^^^ c) ^^^ b) ^^^ a) =
      ((((((((a ^^^ b) ^^^ c) ^^^ d) ^^^ e) ^^^ f) ^^^ g) ^^^ h) ^^^ i) := by
    intro a b c d e f g h i
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_xor]
    cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> cases d.testBit j <;>
    cases e.testBit j <;> cases f.testBit j <;> cases g.testBit j <;> cases h.testBit j <;>
    cases i.testBit j <;> rfl
  rw [hc, ← hdecom x hx]

/-! ### Milestone 3D: Linear Involutions `applyCols_xor` & Generic BFS Forest Reduction -/

def applyCols (c0 c1 c2 c3 c4 c5 c6 c7 x : Nat) : Nat :=
  (if bitAt x 0 then c0 else 0) ^^^ (if bitAt x 1 then c1 else 0) ^^^
  (if bitAt x 2 then c2 else 0) ^^^ (if bitAt x 3 then c3 else 0) ^^^
  (if bitAt x 4 then c4 else 0) ^^^ (if bitAt x 5 then c5 else 0) ^^^
  (if bitAt x 6 then c6 else 0) ^^^ (if bitAt x 7 then c7 else 0)

private theorem bxor_eq_bne (a b : Bool) : (a != b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem bxor_swap4 (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bxor8_interleave (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    ((((((((a0 ^^ b0) ^^ (a1 ^^ b1)) ^^ (a2 ^^ b2)) ^^ (a3 ^^ b3)) ^^
          (a4 ^^ b4)) ^^ (a5 ^^ b5)) ^^ (a6 ^^ b6)) ^^ (a7 ^^ b7)) =
    ((((((((a0 ^^ a1) ^^ a2) ^^ a3) ^^ a4) ^^ a5) ^^ a6) ^^ a7) ^^
     (((((((b0 ^^ b1) ^^ b2) ^^ b3) ^^ b4) ^^ b5) ^^ b6) ^^ b7)) := by
  rw [bxor_swap4 a0 b0 a1 b1,
      bxor_swap4 (a0 ^^ a1) (b0 ^^ b1) a2 b2,
      bxor_swap4 ((a0 ^^ a1) ^^ a2) ((b0 ^^ b1) ^^ b2) a3 b3,
      bxor_swap4 (((a0 ^^ a1) ^^ a2) ^^ a3) (((b0 ^^ b1) ^^ b2) ^^ b3) a4 b4,
      bxor_swap4 ((((a0 ^^ a1) ^^ a2) ^^ a3) ^^ a4) ((((b0 ^^ b1) ^^ b2) ^^ b3) ^^ b4) a5 b5,
      bxor_swap4 (((((a0 ^^ a1) ^^ a2) ^^ a3) ^^ a4) ^^ a5) (((((b0 ^^ b1) ^^ b2) ^^ b3) ^^ b4) ^^ b5) a6 b6,
      bxor_swap4 ((((((a0 ^^ a1) ^^ a2) ^^ a3) ^^ a4) ^^ a5) ^^ a6) ((((((b0 ^^ b1) ^^ b2) ^^ b3) ^^ b4) ^^ b5) ^^ b6) a7 b7]

theorem applyCols_xor (c0 c1 c2 c3 c4 c5 c6 c7 x y : Nat) :
    applyCols c0 c1 c2 c3 c4 c5 c6 c7 (x ^^^ y) =
    applyCols c0 c1 c2 c3 c4 c5 c6 c7 x ^^^ applyCols c0 c1 c2 c3 c4 c5 c6 c7 y := by
  have h1 : ∀ (a b : Bool) (c : Nat),
      (if (a != b) then c else 0) = (if a then c else 0) ^^^ (if b then c else 0) := by
    intro a b c; cases a <;> cases b <;> simp
  unfold applyCols
  simp only [bitAt_xor, h1]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_xor]
  exact bxor8_interleave ..

private theorem list_getD_mem {α : Type} : ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.mem_cons_self ..
  | _ :: l, i + 1, d, hi => List.mem_cons_of_mem _ (list_getD_mem l i d (Nat.lt_of_succ_lt_succ hi))

theorem bfs_forest_sum (f : Nat → Nat) (gs : List (Nat → Nat))
    (hinv : ∀ g ∈ gs, ∀ x < 256, f (g x) = f x)
    (rep par gid dep : Nat → Nat)
    (orbs : List (Nat × Nat))
    (hdep_ok : ∀ x < 256,
      (dep x = 0 → rep x = x) ∧
      (0 < dep x → par x < 256 ∧ dep (par x) < dep x ∧ rep (par x) = rep x ∧
        gid x < gs.length ∧ gs.getD (gid x) id (par x) = x))
    (hrep_mem : ∀ x < 256, rep x ∈ orbs.map Prod.fst)
    (hnodup : (orbs.map Prod.fst).Nodup)
    (hmult : ∀ p ∈ orbs, p.2 = finSum 256 (fun x => if rep x == p.1 then 1 else 0)) :
    finSum 256 f = orbs.foldl (fun acc p => acc + p.2 * f p.1) 0 := by
  have hconst : ∀ d x, x < 256 → dep x ≤ d → f x = f (rep x) := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      have hd0 : dep x = 0 := by omega
      rw [(hdep_ok x hx).1 hd0]
    | succ d ih =>
      intro x hx hd
      by_cases hd0 : dep x = 0
      · rw [(hdep_ok x hx).1 hd0]
      · have ⟨hp_lt, hp_dep, hp_rep, hgid_lt, hg_eq⟩ := (hdep_ok x hx).2 (by omega)
        have hg_mem : gs.getD (gid x) id ∈ gs := list_getD_mem gs (gid x) id hgid_lt
        have hstep : f x = f (par x) := by
          have := hinv _ hg_mem (par x) hp_lt
          rw [hg_eq] at this; exact this
        rw [hstep, ih (par x) hp_lt (by omega), hp_rep]
  have hf_rep : finSum 256 f = finSum 256 (fun x => f (rep x)) :=
    finSum_congr (fun x hx => hconst (dep x) x hx (Nat.le_refl _))
  rw [hf_rep]
  have hpart : ∀ (l : List (Nat × Nat)) (acc : Nat),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, p.2 = finSum 256 (fun x => if rep x == p.1 then 1 else 0)) →
      l.foldl (fun a p => a + p.2 * f p.1) acc =
      acc + finSum 256 (fun x => if rep x ∈ l.map Prod.fst then f (rep x) else 0) := by
    intro l
    induction l with
    | nil => intro acc _ _; simp [finSum_zero]
    | cons p l ih =>
      intro acc hnd hm
      have ⟨hpnm, hlnd⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons]
      rw [ih (acc + p.2 * f p.1) hlnd (fun q hq => hm q (List.mem_cons_of_mem _ hq))]
      have hp_eq : p.2 * f p.1 = finSum 256 (fun x => if rep x == p.1 then f (rep x) else 0) := by
        rw [hm p (List.mem_cons_self ..), ← finSum_mul_right]
        apply finSum_congr; intro x _
        by_cases hrx : rep x = p.1
        · rw [hrx]; simp
        · simp [beq_false_of_ne hrx]
      rw [hp_eq, Nat.add_assoc, ← finSum_add]
      apply congrArg (acc + ·)
      apply finSum_congr; intro x _
      simp only [List.map_cons, List.mem_cons]
      by_cases hrx : rep x = p.1
      · simp only [hrx, beq_self_eq_true, ↓reduceIte, true_or, hpnm, Nat.add_zero]
      · simp only [hrx, beq_false_of_ne hrx, Bool.false_eq_true, ↓reduceIte, false_or, Nat.zero_add]
  rw [hpart orbs 0 hnodup hmult, Nat.zero_add]
  apply finSum_congr; intro x hx
  simp only [hrep_mem x hx, ↓reduceIte]

/-! ### Milestone 3E: V_0 Gauge-Translation Invariance of `c4Sign` -/

def parity8 (x : Nat) : Bool :=
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  (x &&& 1) == 1

def sigNeg (x y : Nat) : Bool :=
  let (l, r) := if parity8 (x &&& 73) then (y, x) else (x, y)
  (parity8 (l &&& 142) && parity8 (r &&& 135)) != (parity8 (l &&& 9) && parity8 (r &&& 9))

theorem parity8_xor_and (a b m : Nat) (hm : m < 256) :
    parity8 ((a ^^^ b) &&& m) = (parity8 (a &&& m) != parity8 (b &&& m)) := by
  have h1 : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> rfl
  have hexp : ∀ z < 256,
      parity8 z = (((((((bitAt z 0 ^^ bitAt z 1) ^^ bitAt z 2) ^^ bitAt z 3) ^^
                     bitAt z 4) ^^ bitAt z 5) ^^ bitAt z 6) ^^ bitAt z 7) := fun z hz => by
    have h := check256_true (fun z => parity8 z ==
      (((((((bitAt z 0 ^^ bitAt z 1) ^^ bitAt z 2) ^^ bitAt z 3) ^^
           bitAt z 4) ^^ bitAt z 5) ^^ bitAt z 6) ^^ bitAt z 7)) rfl z hz
    exact beq_iff_eq.mp h
  have hpxor : ∀ u v : Nat, u < 256 → v < 256 → parity8 (u ^^^ v) = (parity8 u != parity8 v) := by
    intro u v hu hv
    rw [hexp (u ^^^ v) (lxor_lt_pow (k := 8) hu hv), hexp u hu, hexp v hv, bxor_eq_bne]
    simp only [bitAt_xor, bxor_eq_bne]
    exact bxor8_interleave ..
  rw [h1]
  exact hpxor _ _ (land_lt_pow_right (k := 8) hm) (land_lt_pow_right (k := 8) hm)

theorem c4_sigNeg_gauge (x0 x1 x2 x3 t : Nat)
    (ht0 : parity8 (t &&& 73) = false)
    (h01 : parity8 (x0 &&& 73) ≠ parity8 (x1 &&& 73))
    (h12 : parity8 (x1 &&& 73) ≠ parity8 (x2 &&& 73))
    (h23 : parity8 (x2 &&& 73) ≠ parity8 (x3 &&& 73)) :
    ((sigNeg (x0 ^^^ t) (x1 ^^^ t) != sigNeg (x1 ^^^ t) (x2 ^^^ t)) !=
     (sigNeg (x2 ^^^ t) (x3 ^^^ t) != sigNeg (x3 ^^^ t) (x0 ^^^ t))) =
    ((sigNeg x0 x1 != sigNeg x1 x2) != (sigNeg x2 x3 != sigNeg x3 x0)) := by
  have hside : ∀ u, parity8 ((u ^^^ t) &&& 73) = parity8 (u &&& 73) := fun u => by
    rw [parity8_xor_and u t 73 (by omega), ht0]; simp
  have h142 : ∀ u, parity8 ((u ^^^ t) &&& 142) = (parity8 (u &&& 142) != parity8 (t &&& 142)) :=
    fun u => parity8_xor_and u t 142 (by omega)
  have h135 : ∀ u, parity8 ((u ^^^ t) &&& 135) = (parity8 (u &&& 135) != parity8 (t &&& 135)) :=
    fun u => parity8_xor_and u t 135 (by omega)
  have h9 : ∀ u, parity8 ((u ^^^ t) &&& 9) = (parity8 (u &&& 9) != parity8 (t &&& 9)) :=
    fun u => parity8_xor_and u t 9 (by omega)
  have hre : ∀ p1 q1 p2 q2 p3 q3 p4 q4 : Bool,
      (((p1 != q1) != (p2 != q2)) != ((p3 != q3) != (p4 != q4))) =
      (((p1 != p2) != (p3 != p4)) != ((q1 != q2) != (q3 != q4))) := by
    intro p1 q1 p2 q2 p3 q3 p4 q4
    cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> cases p3 <;> cases q3 <;> cases p4 <;> cases q4 <;> rfl
  have hbil1 : ∀ u0 u2 v1 v3 su sv : Bool,
      ((((u0 != su) && (v1 != sv)) != ((u2 != su) && (v1 != sv))) !=
       (((u2 != su) && (v3 != sv)) != ((u0 != su) && (v3 != sv)))) =
      (((u0 && v1) != (u2 && v1)) != ((u2 && v3) != (u0 && v3))) := by
    intro u0 u2 v1 v3 su sv
    cases u0 <;> cases u2 <;> cases v1 <;> cases v3 <;> cases su <;> cases sv <;> rfl
  have hbil2 : ∀ u1 u3 v0 v2 su sv : Bool,
      ((((u1 != su) && (v0 != sv)) != ((u1 != su) && (v2 != sv))) !=
       (((u3 != su) && (v2 != sv)) != ((u3 != su) && (v0 != sv)))) =
      (((u1 && v0) != (u1 && v2)) != ((u3 && v2) != (u3 && v0))) := by
    intro u1 u3 v0 v2 su sv
    cases u1 <;> cases u3 <;> cases v0 <;> cases v2 <;> cases su <;> cases sv <;> rfl
  have hmain1 : ∀ u0 u2 v1 v3 su sv c0 c2 d1 d3 sc : Bool,
      ((((u0 != su && v1 != sv) != (c0 != sc && d1 != sc)) != ((u2 != su && v1 != sv) != (c2 != sc && d1 != sc))) !=
       (((u2 != su && v3 != sv) != (c2 != sc && d3 != sc)) != ((u0 != su && v3 != sv) != (c0 != sc && d3 != sc)))) =
      ((((u0 && v1) != (c0 && d1)) != ((u2 && v1) != (c2 && d1))) !=
       (((u2 && v3) != (c2 && d3)) != ((u0 && v3) != (c0 && d3)))) := by
    intro u0 u2 v1 v3 su sv c0 c2 d1 d3 sc
    rw [hre, hbil1 u0 u2 v1 v3 su sv, hbil1 c0 c2 d1 d3 sc sc, ← hre]
  have hmain2 : ∀ u1 u3 v0 v2 su sv c1 c3 d0 d2 sc : Bool,
      ((((u1 != su && v0 != sv) != (c1 != sc && d0 != sc)) != ((u1 != su && v2 != sv) != (c1 != sc && d2 != sc))) !=
       (((u3 != su && v2 != sv) != (c3 != sc && d2 != sc)) != ((u3 != su && v0 != sv) != (c3 != sc && d0 != sc)))) =
      ((((u1 && v0) != (c1 && d0)) != ((u1 && v2) != (c1 && d2))) !=
       (((u3 && v2) != (c3 && d2)) != ((u3 && v0) != (c3 && d0)))) := by
    intro u1 u3 v0 v2 su sv c1 c3 d0 d2 sc
    rw [hre, hbil2 u1 u3 v0 v2 su sv, hbil2 c1 c3 d0 d2 sc sc, ← hre]
  unfold sigNeg
  simp only [hside]
  cases hs0 : parity8 (x0 &&& 73) with
  | false =>
    have hs1 : parity8 (x1 &&& 73) = true := by rw [hs0] at h01; cases h : parity8 (x1 &&& 73) <;> simp_all
    have hs2 : parity8 (x2 &&& 73) = false := by rw [hs1] at h12; cases h : parity8 (x2 &&& 73) <;> simp_all
    have hs3 : parity8 (x3 &&& 73) = true := by rw [hs2] at h23; cases h : parity8 (x3 &&& 73) <;> simp_all
    simp only [hs1, hs2, hs3, Bool.false_eq_true, ↓reduceIte, h142, h135, h9]
    exact hmain1 ..
  | true =>
    have hs1 : parity8 (x1 &&& 73) = false := by rw [hs0] at h01; cases h : parity8 (x1 &&& 73) <;> simp_all
    have hs2 : parity8 (x2 &&& 73) = true := by rw [hs1] at h12; cases h : parity8 (x2 &&& 73) <;> simp_all
    have hs3 : parity8 (x3 &&& 73) = false := by rw [hs2] at h23; cases h : parity8 (x3 &&& 73) <;> simp_all
    simp only [hs1, hs2, hs3, Bool.false_eq_true, ↓reduceIte, h142, h135, h9]
    exact hmain2 ..


/-! ## Section 5: Embedded Row-Mask Trees, `evalPairMask_eq` & `evalC4At_eq` -/

def sBit (isRed : Bool) (z : Nat) : Bool := if isRed then hBit z else bBit z

def wEntry (isRed : Bool) (x y : Nat) : Nat :=
  let z := x ^^^ y
  if isRed then if hBit z then D_DEN else if fBit z then P_NUM else 0
  else if fBit z then A_AMP else if hBit z then 0 else D_DEN

def fracList : List Nat := [64, 91, 109, 118, 135, 142, 149, 156, 163, 170, 177, 184, 192, 219, 237, 246]

theorem hBit_fBit_disj : ∀ z < 256, (!(hBit z && fBit z)) = true :=
  check256_true (fun z => !(hBit z && fBit z)) rfl

theorem bBit_eq : ∀ z < 256, bBit z = (!hBit z && !fBit z) := fun z hz => by
  have h := check256_true (fun z => bBit z == (!hBit z && !fBit z)) rfl z hz
  exact beq_iff_eq.mp h

theorem sBit_fBit_disj (isRed : Bool) : ∀ z < 256, (sBit isRed z && fBit z) = false := by
  intro z hz
  cases isRed with
  | true =>
    have h := hBit_fBit_disj z hz
    unfold sBit; simp only [↓reduceIte]
    cases h1 : hBit z <;> cases h2 : fBit z <;> simp_all
  | false =>
    unfold sBit; simp only [Bool.false_eq_true, ↓reduceIte, bBit_eq z hz]
    cases hBit z <;> cases fBit z <;> rfl

theorem wEntry_sym (isRed : Bool) (x y : Nat) : wEntry isRed x y = wEntry isRed y x := by
  unfold wEntry; rw [Nat.xor_comm]

theorem wEntry_eq_sf (isRed : Bool) (x y : Nat) (hx : x < 256) (hy : y < 256) :
    wEntry isRed x y =
      D_DEN * (if sBit isRed (x ^^^ y) then 1 else 0) +
      (if isRed then P_NUM else A_AMP) * (if fBit (x ^^^ y) then 1 else 0) := by
  have hlt : x ^^^ y < 256 := Nat.xor_lt_two_pow (n := 8) hx hy
  have hdisj := hBit_fBit_disj (x ^^^ y) hlt
  have hb := bBit_eq (x ^^^ y) hlt
  unfold wEntry sBit
  cases isRed <;> cases h1 : hBit (x ^^^ y) <;> cases h2 : fBit (x ^^^ y) <;> simp_all

theorem fBit_implies_side_true : ∀ z < 256, fBit z = true → parity8 (z &&& 73) = true := by
  intro z hz hf
  have h := check256_true (fun z => !fBit z || parity8 (z &&& 73)) rfl z hz
  simp only [hf, Bool.not_true, Bool.false_or] at h
  exact h

theorem fBit_implies_side_ne (x y : Nat) (hx : x < 256) (hy : y < 256) (hf : fBit (x ^^^ y) = true) :
    parity8 (x &&& 73) ≠ parity8 (y &&& 73) := by
  have ht := fBit_implies_side_true (x ^^^ y) (Nat.xor_lt_two_pow (n := 8) hx hy) hf
  rw [parity8_xor_and x y 73 (by omega)] at ht
  intro heq; rw [heq] at ht; simp at ht

theorem side_eq_implies_fBit_false (x y : Nat) (hx : x < 256) (hy : y < 256)
    (heq : parity8 (x &&& 73) = parity8 (y &&& 73)) : fBit (x ^^^ y) = false := by
  cases hf : fBit (x ^^^ y)
  · rfl
  · exact absurd heq (fBit_implies_side_ne x y hx hy hf)

theorem sigNeg_sym_of_side_ne (x y : Nat) (hne : parity8 (x &&& 73) ≠ parity8 (y &&& 73)) :
    sigNeg x y = sigNeg y x := by
  unfold sigNeg
  cases hx : parity8 (x &&& 73) <;> cases hy : parity8 (y &&& 73) <;> simp_all

def hRowTree : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10513395066818275147826100799711769550310436362030798385808594331071048783742) (.leaf 19558429897228951121472772070375864724830591043432370940668888196814782278589)) (.node (.leaf 35187392175775867100296992954044528139036360211154355524024831983291156221403) (.leaf 64581182727097107318026509958007969101548547883135341468919162634428434255591))) (.node (.node (.leaf 51514010512745446594962159736671627554219554604762116191399062688464704205287) (.leaf 80885998451464354871790700478954590822093965211550778869950984726718893437659)) (.node (.leaf 96223741539749074449109063459971524991500730674887967825643569389006543443133) (.leaf 105156512552077254255880369716150168603650333749321182820615532547038134200446)))) (.node (.node (.node (.leaf 28085637858521062240631512311237873183705223352339545181879336042458746289687) (.leaf 27668526044063427832432857740973526725447984038611767036432763028409889766699)) (.node (.leaf 91956786469430796947985246099123838177887718851261335184265550564191369485133) (.leaf 90261933562911754505450198340305193879230519127344838943481541558522888120206))) (.node (.node (.leaf 102875656583527189538569529797586572561878298303705708127885901105490711603057) (.leaf 95753047148509653345843977775336756172447090864963568359921670048907220278194)) (.node (.leaf 85409688770823375321489438820187828261760615406181620375631461682178026552788) (.leaf 56496863775100522734645419019669336350927320937311918969789789027024200892136))))) (.node (.node (.node (.node (.leaf 42927476722023594108791840071323012998217864255259191615915147195437213974807) (.leaf 78624992824640593882281689787602248248774552456849439000637354540325381423659)) (.node (.leaf 41475504924704771839333527825664492745702260427125317821144047249608618484813) (.leaf 75736884856643316598087946428999638125478618220492962243501122537099580872846))) (.node (.node (.leaf 103831320640969417125308248072006545048856941112129697986481207294248163416177) (.leaf 98741482422649425271904272822643010736015637844771401573839421272051458712754)) (.node (.leaf 81946068260581683703044971977297524259577686092430108463151197727739470496468) (.leaf 55224409560257015352983919548193330904872423239592143312152807684070537331176)))) (.node (.node (.node (.leaf 105103093037335030742739989793581743133994673033793697075587881599681097570177) (.leaf 96196410614491535981603616855006170031081965101001380105284120925085918505794)) (.node (.leaf 80673873264584047647125939099620321131406274598625038426048746782805199768868) (.leaf 51407792627294195327752481584275394383611836841398904156899307051008505318936))) (.node (.node (.leaf 64634602220453914583725123211118486661827463927829476208355500262476961902872) (.leaf 35214723068835929087278541570081222994092543980014249711826547310419156054564)) (.node (.leaf 19770555051855616167090695232667686902486304651907103958285975047310033605698) (.leaf 10619612930687530222763721484251838884698526256575560786671073801028378355841)))))) (.node (.node (.node (.node (.node (.leaf 53784429310327488338791622649890855603286903325144042102767164481568761807127) (.leaf 84053913465853207445243277160044426485818323384758511641557806145565452550699)) (.node (.leaf 98467616301860083924106336189190121123307660773258148254174660077369904342093) (.leaf 104232389236204039102383700402285120604463320088912632327465491347828016421006))) (.node (.node (.leaf 46840095962929826402504717693043274947143892294299921046215437568378800707697) (.leaf 70245070315535454416817835062789738559575919984926866451827248653457378518194)) (.node (.leaf 71089388502774934507497274932441176508629370569715428281765286011420822094548) (.leaf 49795209618258786912855967933730294299380955083552342967217647214871806312936)))) (.node (.node (.node (.leaf 105145958509740864563858754260813595437565476124272372331466028406254435047297) (.leaf 96217638040353444195533783273879223061329403521567596482858115565080848640834)) (.node (.leaf 80895318537042288359700879788668673029006507484803700100367839058309470637348) (.leaf 51517840210239396406346803379906638008904388172078367277612060392551097667096))) (.node (.node (.leaf 64410468812731807133480474165709151374466623839245905328697931073331959591192) (.leaf 35101980341147685608074042817420518838518497292555940204014330153244591764004)) (.node (.leaf 19726862460907054118996635886555532017450699345303841254611373805770317222978) (.leaf 10597556229520070500953500617062028768210627726231237828451090294685149161601))))) (.node (.node (.node (.node (.leaf 105163557966380815396317033202664328851076937770981035088273584846920450828417) (.leaf 96004684668687448305971815710784808130803544666759505267172157038738916758594)) (.node (.leaf 80569728641378854241247350343279875263615011425218367979456330627334020117028) (.leaf 51141211908713158901878193099067096131448023249107422296406192647006826950936))) (.node (.node (.leaf 64243274007703313603280616425132979448839323180485786541281753488000050892312) (.leaf 34836228598760314257659875653613072306137609507416603787221365520912214019364)) (.node (.leaf 19454070935743720092700843080925642312026050739718556601736791009642744654658) (.leaf 10405722189514760446680051711346643201967570791174942569422236261043757651841)))) (.node (.node (.node (.leaf 58307557548584065809598083908546007865337884802610938199990268574589224321512) (.leaf 29324062067275191555187202687136663750081063004918366697210809235973628642004)) (.node (.leaf 14789744312136582168210868946722833458691280986354146383064065101092429767858) (.leaf 7437445405746449867609544666713268075509911833616305019937325997561354918001))) (.node (.node (.leaf 3870377911769328695857027908116556934334862734750633246573618571654918051982) (.leaf 1945834239780504067527643204862430807141671208705034784309317696383994831949)) (.node (.leaf 980901133359733099449981363842456550361839053183376993670138997144553669163) (.leaf 493112039305850114612000767639660505055464447932375463117414230695920894231))))))) (.node (.node (.node (.node (.node (.node (.leaf 10170819768613639375452661833116657532982500659027304666162364225239546128512) (.leaf 18878248880464728548328956722331836055012037480016099985623422620027478922304)) (.node (.leaf 33393152019245133572784972368442422787610092364199777040419143684025285259808) (.leaf 61012579524157284733207752355879691567385928561792841361648462239573182869776))) (.node (.node (.leaf 44227101871826547122011689235072678521977743923941288298578321792112440282632) (.leaf 66396974279587912298316871267061591558208518992323381586935901732302110936324)) (.node (.leaf 67051273579449555051457130325221168590694113399289182189024487096469194222338) (.leaf 47150729735986890320715895829889239449510886000116509354829842122167461287681)))) (.node (.node (.node (.leaf 56127213161153043464260900532076534604572977657362144188269370446794710221032) (.leaf 85108696727006272926796060599965243985051951173294346349438267136570472087764)) (.node (.leaf 95568211476752823915548743893004687139507786279886143748750887560047723356338) (.leaf 102912553309703088384502478964784441438611152576584334205022841868129577341041))) (.node (.node (.leaf 90181742174951826976780581161918327348271369966164092791928589295978189097102) (.leaf 92077560118011430589314664653465560367340408678400356903898256221397778629709)) (.node (.leaf 27852657716209176591292229342746362463353520259873133052814352998479320384043) (.leaf 28227199555408564044624478455417979063424767362815303093237420394876123349271))))) (.node (.node (.node (.node (.leaf 55578096468814927987844120695802260557876704637577213947850850738495408862952) (.leaf 82236417831962620849845187581483097210472977126053144355174271949367360403924)) (.node (.leaf 98915675607647616933696730684656210005225077433427314481594061447664645495218) (.leaf 103778460159275297821717334649838299546066303667235910271160814043371419002481))) (.node (.node (.leaf 75561656421277458435287307507755187761076180604407731481087702754745830107022) (.leaf 41184451368035226541707063345201544937530185457842664469639588688630349339469)) (.node (.leaf 78270581230083460946515658855426328454552154034290306596041050570535381146923) (.leaf 42530495151681652791194970912525085691545563760477985143390326962300903321111)))) (.node (.node (.node (.leaf 101534489834395208157921232191453465599593887329180136534399895557736942332022) (.leaf 94402170457960802454091596269404064679297118471427186402907125005727126836409)) (.node (.leaf 79993692247819825073982123751576292461228516743077140690869442221473415738073) (.leaf 51065217329089559555379042617680282366043545471832309538566931522507638927846))) (.node (.node (.leaf 6628819404363550648560649324857557507926182562021555356431350281216310808167) (.leaf 6042255108536409689626608435330866593644505487224319052546719187074280148379)) (.node (.leaf 5281530879979173593616866020774687638960062725000903326279296106216284695453) (.leaf 3332704289768630749813250982652889852697071242444681365553897942743097218926)))))) (.node (.node (.node (.node (.node (.leaf 50108942279829265582262309528019659798426890504483843743775050852800709680872) (.leaf 71359999057277844883454328524376181272322019310754166482271330625910705335764)) (.node (.leaf 70197952082168125234085395624938763835558425286286701810201575454239284222898) (.leaf 46675358181589840372186490924843654805945595052282769942997323751204244137841))) (.node (.node (.leaf 104280266645872671496867920552034992206635179068302390597351155536372871456142) (.leaf 98286645618167435640447223283628399980195883416513994405622919304338096773709)) (.node (.leaf 83740008249566268386549555556920424068122690111000306475461763314138289583403) (.leaf 53406634625580813880419465727611143261248825989228713664853219154539273026071)))) (.node (.node (.node (.leaf 90656934337864421990384925048920596173537442675046583198563967187253806491742) (.leaf 88930729399434544722583312772280274028824848532646934066710237005738995864749)) (.node (.leaf 22889535720951924424536405902407743875009654218143412105718542532159080346203) (.leaf 22345372249939877008694870245156281608360528568785867735991114025372832657831))) (.node (.node (.leaf 63730287795967584560336658817665122704384453683989459343890425754915276164837) (.leaf 34759405042943049835700603850825406821046042874129014941660981505841133931994)) (.node (.leaf 16158259257967231534177878284427254483551710024375741401286970871894691294133) (.leaf 8803316072989336973441480031459923416928885945489011882224153580156473579386))))) (.node (.node (.node (.node (.leaf 75991090006081295998665100067913972450217776976847779949733901303144644089662) (.leaf 37998901852597084370807341824523878976717886527437944848807161175412751739709)) (.node (.leaf 73282820000459954768296879841680926231202426581801073596845649873273116315083) (.leaf 36652187736836716328404363887174096867737401172617119166970534250007189622471))) (.node (.node (.leaf 62449033851172580075768595839530874097242280208773254799506609590489054081507) (.leaf 31267625395820491672841118051484794772149815313790743576653783702916597396179)) (.node (.leaf 19111495637539084320327404114330530294645566466832787846177502014756233139388) (.leaf 9725541172750537873536236363302614532202812008784399813196858637874032535676)))) (.node (.node (.node (.leaf 750526493969867079400874431104542067090081667037384110268421391680624541207) (.leaf 1054397847583232865166262122885306462738216804939565235587066541384340946219)) (.node (.leaf 2095829903561219606421920311054588245602075110122767401529219184317167291213) (.leaf 3761958375248227111080231544842072270922302101743539139599539642692008396686))) (.node (.node (.leaf 7481802919091355663420525701997405896472655541594217103612206333732661355377) (.leaf 14596453986571837946579923829341678367041380037149534217915089765083576456114)) (.node (.leaf 29022476435991714323079369584681117971388900682710738658342055488062303354068) (.leaf 57933282722248695208975203626631377764819154310834201822040476780292478762216)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 10513395066818275152975767047231292702128611009310312649978890333329409222657) (.leaf 19558429897228951125653951323406927375241887523543632292249421810888022971394)) (.node (.leaf 35187392175775867102854755553069277031510663059730776114359981108945973584388) (.leaf 64581182727097107317492071262892485562532451657118459318257016103567392592136))) (.node (.node (.leaf 51514010512745446596048741496976913235358118670550079033937074638418007067152) (.leaf 80885998451464354870082809641804535253356232387963123683097149693949626828064)) (.node (.leaf 96223741539749074446534910115806923816941703057598692040000986246629497711168) (.leaf 105156512552077254253900686244225458774373711406221639738781301127876684486016)))) (.node (.node (.node (.leaf 28085637858521062240774150764673213233433356510407135642633391169684137443752) (.leaf 27668526044063427829457743088518978031009873419890037894255301129962537157204)) (.node (.leaf 91956786469430796943704278280546994923840526423520815222300451626481679533218) (.leaf 90261933562911754500470652348429333266268246546469374015801695881423141406801))) (.node (.node (.leaf 102875656583527189534282889258014813463284776309668288136282651742188048093322) (.leaf 95753047148509653341742602457147984752182866481539602796054364192157508116549)) (.node (.leaf 85409688770823375321602056509125590803971191655226239687376826676823797088298) (.leaf 56496863775100522736280580215665063451289389700281174613750252213212074639381))))) (.node (.node (.node (.node (.leaf 42927476722023594108944306173478381443850082964203945831657498209291941801672) (.leaf 78624992824640593879446157932306402952246490613780948463606177621285015821764)) (.node (.leaf 41475504924704771834861457523424661712137347993048183143806684773236525538098) (.leaf 75736884856643316593064226330734226195540479268284749487348995267200220161841))) (.node (.node (.leaf 103831320640969417121811397171262626483966304653438164143125565410463393572492) (.leaf 98741482422649425270571454547536947272939149936692324988007757530369890507084)) (.node (.leaf 81946068260581683700440552309684052712893218104996559158599629661077302720803) (.leaf 55224409560257015353863637563048866717060067959793326382358136093247321175571)))) (.node (.node (.node (.leaf 105103093037335030737812156779303987840825056944900876407563149816814679672942) (.leaf 96196410614491535977546768420784546318116411291771989844893769043605556872349)) (.node (.leaf 80673873264584047644680968705521262953220266485169593362347721446624619279003) (.leaf 51407792627294195328468368364039527000225423850639345427760815000346241872231))) (.node (.node (.leaf 64634602220453914586138834060674660062202678175257326458094646500105264991462) (.leaf 35214723068835929091318999262653851819846867369606336392001156999182985546969)) (.node (.leaf 19770555051855616172008954046144699054455144539243292398876215832013993288633) (.leaf 10619612930687530228284082714652439816865202877039601026476553859934662759286)))))) (.node (.node (.node (.node (.node (.leaf 53784429310327488339240493995339183970967037386507262723509787167934203591392) (.leaf 84053913465853207442997294098287289658399517786230985578754457064488675620304)) (.node (.leaf 98467616301860083921191019278149429142541241431239468631050125167661480663728) (.leaf 104232389236204039100455556817561920045386151417124981658472338648495168939376))) (.node (.node (.leaf 46840095962929826397451017264989456721820147695411855619524744653069714171662) (.leaf 70245070315535454412389538690159989406971921470212847624855013018675335355149)) (.node (.leaf 71089388502774934504596420441192972545240182599667081332483531359983125769483) (.leaf 49795209618258786913146167436898975698254254228069675361970040917613013261831)))) (.node (.node (.node (.leaf 105145958509740864559520593283704044212784712171975665385887714615574297763962) (.leaf 96217638040353444191773588025842969708332526879088094933923545469527719006389)) (.node (.leaf 80895318537042288360351600242563285994507118852832027872173155062275491082458) (.leaf 51517840210239396408619673570179736229158620799925691525542712519794333479141))) (.node (.node (.leaf 64410468812731807132798785615480955552324189917134270086158978648869458480807) (.leaf 35101980341147685610557809307662739006367427917367945689313431413027182349659)) (.node (.leaf 19726862460907054123325312339236432999851909038180619770671578960766702980013) (.leaf 10597556229520070506177298571486046092942551134969020674398830336563973982046))))) (.node (.node (.node (.node (.leaf 105163557966380815392773623019362154407225794600487411950111609869009080555132) (.leaf 96004684668687448304984375406198562636493949708165598407877540186389285448124)) (.node (.leaf 80569728641378854239183704831766081350265743689476248951440184287896418666963) (.leaf 51141211908713158903395238480893884890664236815228427996799499894681213372131))) (.node (.node (.leaf 64243274007703313602688134003591944750649799674552706991818711972649414582727) (.leaf 34836228598760314260350391347140031257168671486213794902202426009894700028619)) (.node (.leaf 19454070935743720096881159308387396214628138430651777599856525330390396408893) (.leaf 10405722189514760451853569522460560538335256685095255130121724323778158618686)))) (.node (.node (.node (.leaf 58307557548584065812649120552497678302991356819670318062654106050874626964502) (.leaf 29324062067275191559768444947546595767777664813002812515429819147560299117609)) (.node (.leaf 14789744312136582173474522152151999454849407181145077358713935927366144152393) (.leaf 7437445405746449873083366075911343327819373835080216762220801660738936890246))) (.node (.node (.leaf 3870377911769328701126407642005942984790258504278044538463113395412354451297) (.leaf 1945834239780504072123347888145019131809764108532358819099071240364065803154)) (.node (.leaf 980901133359733102531321261484551596725303023573524510000402858436006329748) (.leaf 493112039305850114583250405400228619499452127354122690872291988698113654376))))))) (.node (.node (.node (.node (.node (.node (.leaf 105165395101626508035828987825420902019032274051179394135016078324977153665152) (.leaf 96007392487432813275469074480866587254952272459411233903534458390729226245184)) (.node (.leaf 80575544084760860370831003345875877624610968110811890518669544740021150593568) (.leaf 51153925692274672869561392395274832229537704044890527928702634303610359476496))) (.node (.node (.leaf 64270997519338968275067003915771093015109427487216350412977125438431175806472) (.leaf 34891949100847279820632039448800801238991966428784231376533684473894137580804)) (.node (.leaf 19566525633161574533067752303943052032193139148063334234561185822602525616898) (.leaf 10632015382438999768589852255164059161109136357612559057496717039000916268801)))) (.node (.node (.node (.leaf 58758428206744498360461652410808748312849225434876613788700400943138635940072) (.leaf 30227518143233874486345552086052572493777718816781004848873545428446477893844)) (.node (.leaf 16598293739679133690188469763203885821823662850138729946743412466012472811698) (.leaf 11056142794302905565084690491591414576020908856803352058901188995877370728561))) (.node (.node (.leaf 11107181205483365144552453065843671919951626286606868972028724254886488115342) (.leaf 16420539273154084812560434460294348597670003027954018961394311769482715661389)) (.node (.leaf 29930087402216713495872563817974548254634499348830408925712219361745626268203) (.leaf 58390599657202565535593207455896437570742196189450425898569538920722788647191))))) (.node (.node (.node (.node (.leaf 58390599635191065956611036666542366398160865505990253172620820178432637826792) (.leaf 29930087384469336754446590111444477793339341419299699915377610548976950491604)) (.node (.leaf 16420539262592530480941837651146888812731394372003442251886450009825815353778) (.leaf 11107181208622244008171576844747735351022171535278650922745504870145912268401))) (.node (.node (.leaf 11056142791333671150062390500298874538343488169518786998065524886966070962062) (.leaf 16598293750390663546903165779563191785744898307984573406472507916972980476749)) (.node (.leaf 30227518161082054453862484607758280636878501276073653009926981315704154922283) (.leaf 58758428228753539324971704760809618665896265778054373558728043689609068113431)))) (.node (.node (.node (.leaf 10632015382036749449241306878863329951483265140379171273339608288467526150262) (.leaf 19566525646045191496138990478160608338363798661390292006945941614966827439289)) (.node (.leaf 34891949120077716756442057098752251677333097789916899613608942746926633366233) (.leaf 64270997541150587860336386508612667721175816876413462255946358494215376302566))) (.node (.node (.leaf 51153925714062339436351704438714857873042003205180119724296009172133136469607) (.leaf 80575544104074719888283663157096124028929396053246834905182883711323707624859)) (.node (.leaf 96007392500456018518705895044460637437533849985182866009707269275096661568413) (.leaf 105165395101396884642831662698095566433361987614036879948708021765248092936046)))))) (.node (.node (.node (.node (.node (.leaf 58389157111336249815062542922103149378639162757083345936880844648724863803112) (.leaf 29928924323157347235838048225571195724726260546506901352874088736042413567444)) (.node (.leaf 16419847130443004350682768393412071879737026370966962448717127263797734235058) (.leaf 11107386936836049717019063509538219013330169477253042016279760819742147323761))) (.node (.node (.leaf 11055948224367475918352277909582093803080124901939296885486104874690394973582) (.leaf 16598995749730106188846264485321972139558451348506372859100008387932765542989)) (.node (.leaf 30228687854439725560958922398827775296936286711560261810051959073626157528363) (.leaf 58759870590851143720746580606851905047162131568538307673896721324253149690391)))) (.node (.node (.node (.leaf 10631989042570770131194255806901292279706073874770081523645557115306607372382) (.leaf 19567369991730970679342157386905036542397763586778169036346279065276056851629)) (.node (.leaf 34893209397473965662138938256826231940833134428457785452953009081105920143963) (.leaf 64272426962671252570982988849570239619713463733430048653992835380163434672551))) (.node (.node (.leaf 51155353571929957268324240188792559078133586657660771139415522662534805032677) (.leaf 80576809827297097578246945564989455714937975858545192638404324537374025600474)) (.node (.leaf 96008245958464726063728151318930884791954616663413967222313191163513258912693) (.leaf 105165380031016656967508460327459108563034553969361293421236274380169133168506))))) (.node (.node (.node (.node (.leaf 10626709206529833586829039400387821441961591123709083826376860231155910711102) (.leaf 19783843265828805717506163093190955298935108445785487340973951537754565520189)) (.node (.leaf 35215279390705560631932040580981924900372576630886646985282471018470552260043) (.leaf 64636735643598475787319610609711451601509137858781832909232955204209558523591))) (.node (.node (.leaf 51519662252833413870997624895353209905642606620747912899398784950689741042147) (.leaf 80898879820611465926703072311027286534726659088078552448035151242095873602259)) (.node (.leaf 96224719232701063091923595564264798506585295199720204221057199544333912233148) (.leaf 105160100195147003949269456281812954091805108516833882866836235482375864707196)))) (.node (.node (.node (.leaf 57032218624456023004825499774602460755455042173651397317322408012494850113047) (.leaf 85563401365027896712105342724014905254094213702210973581944030540574357273899)) (.node (.leaf 99193093476873972505360820171706485927869272953819843395118842595241421949773) (.leaf 104736141015917288281219670841530990021514423219722959419485968879955915294606))) (.node (.node (.leaf 104684702297340601932766340401744937760356205391162725337971368032878840898417) (.leaf 99372242117434155993431994951875728709960315915535363083483063612461773673394)) (.node (.leaf 85863164931905827498704481913997409949397971597205462263034235033072889609428) (.leaf 57402932147991452201220044769171321905128417381097673006321678955381863906536)))))))))
def fRowTree : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 113299068871412234784801180163379913387740185564219921975932157778020270080) (.leaf 226266852654431022484831891217351694114195429268872350180254191340423741440)) (.node (.leaf 29152976779467949982492063526320838362552293414585102841603890445172080640) (.leaf 56980817944415236710975717788894316739069775996617514925891053954562785280))) (.node (.node (.leaf 7081205231780552850263704899284869754744231166297203835498544820775813120) (.leaf 14141685004560733641587492299742652740988711761544668972683490632925184000)) (.node (.leaf 1822064405546445549765245903957566718224112344282516073615237475572121600) (.leaf 3561302799941404224946296594765612167968110326974384396336118203385118720)))) (.node (.node (.node (.leaf 28948023172050634820815044990054473281632068117753517144657743302701329940480) (.leaf 57896045050018893104653851941997116650480783271452619488818439779452914237440)) (.node (.leaf 7237009028206264789482461223001676088036496115901843832896230969366009610240) (.leaf 14474012880101535357329850698029200701090839142593997104742563326568200929280))) (.node (.node (.leaf 1809251448305640745423781163785545232575940064323632570247840667218655313920) (.leaf 3618502815652457269467196642415997933910886519194749635141031289841673830400)) (.node (.leaf 452313064276106609216537587149186728359298918458790776008408918529985740800) (.leaf 904625805013107153229698905247694536693696722404747776364045162542079672320))))) (.node (.node (.node (.node (.leaf 14474012880101535357329850698029200701090839142593997104742563326568200929280) (.leaf 7237009028206264789482461223001676088036496115901843832896230969366009610240)) (.node (.leaf 57896045050018893104653851941997116650480783271452619488818439779452914237440) (.leaf 28948023172050634820815044990054473281632068117753517144657743302701329940480))) (.node (.node (.leaf 904625805013107153229698905247694536693696722404747776364045162542079672320) (.leaf 452313064276106609216537587149186728359298918458790776008408918529985740800)) (.node (.leaf 3618502815652457269467196642415997933910886519194749635141031289841673830400) (.leaf 1809251448305640745423781163785545232575940064323632570247840667218655313920)))) (.node (.node (.node (.leaf 56980817944415236710975717788894316739069775996617514925891053954562785280) (.leaf 29152976779467949982492063526320838362552293414585102841603890445172080640)) (.node (.leaf 226266852654431022484831891217351694114195429268872350180254191340423741440) (.leaf 113299068871412234784801180163379913387740185564219921975932157778020270080))) (.node (.node (.leaf 3561302799941404224946296594765612167968110326974384396336118203385118720) (.leaf 1822064405546445549765245903957566718224112344282516073615237475572121600)) (.node (.leaf 14141685004560733641587492299742652740988711761544668972683490632925184000) (.leaf 7081205231780552850263704899284869754744231166297203835498544820775813120)))))) (.node (.node (.node (.node (.node (.leaf 3618502815652457269467196642415997933910886519194749635141031289841673830400) (.leaf 1809251448305640745423781163785545232575940064323632570247840667218655313920)) (.node (.leaf 904625805013107153229698905247694536693696722404747776364045162542079672320) (.leaf 452313064276106609216537587149186728359298918458790776008408918529985740800))) (.node (.node (.leaf 57896045050018893104653851941997116650480783271452619488818439779452914237440) (.leaf 28948023172050634820815044990054473281632068117753517144657743302701329940480)) (.node (.leaf 14474012880101535357329850698029200701090839142593997104742563326568200929280) (.leaf 7237009028206264789482461223001676088036496115901843832896230969366009610240)))) (.node (.node (.node (.leaf 14141685004560733641587492299742652740988711761544668972683490632925184000) (.leaf 7081205231780552850263704899284869754744231166297203835498544820775813120)) (.node (.leaf 3561302799941404224946296594765612167968110326974384396336118203385118720) (.leaf 1822064405546445549765245903957566718224112344282516073615237475572121600))) (.node (.node (.leaf 226266852654431022484831891217351694114195429268872350180254191340423741440) (.leaf 113299068871412234784801180163379913387740185564219921975932157778020270080)) (.node (.leaf 56980817944415236710975717788894316739069775996617514925891053954562785280) (.leaf 29152976779467949982492063526320838362552293414585102841603890445172080640))))) (.node (.node (.node (.node (.leaf 1822064405546445549765245903957566718224112344282516073615237475572121600) (.leaf 3561302799941404224946296594765612167968110326974384396336118203385118720)) (.node (.leaf 7081205231780552850263704899284869754744231166297203835498544820775813120) (.leaf 14141685004560733641587492299742652740988711761544668972683490632925184000))) (.node (.node (.leaf 29152976779467949982492063526320838362552293414585102841603890445172080640) (.leaf 56980817944415236710975717788894316739069775996617514925891053954562785280)) (.node (.leaf 113299068871412234784801180163379913387740185564219921975932157778020270080) (.leaf 226266852654431022484831891217351694114195429268872350180254191340423741440)))) (.node (.node (.node (.leaf 452313064276106609216537587149186728359298918458790776008408918529985740800) (.leaf 904625805013107153229698905247694536693696722404747776364045162542079672320)) (.node (.leaf 1809251448305640745423781163785545232575940064323632570247840667218655313920) (.leaf 3618502815652457269467196642415997933910886519194749635141031289841673830400))) (.node (.node (.leaf 7237009028206264789482461223001676088036496115901843832896230969366009610240) (.leaf 14474012880101535357329850698029200701090839142593997104742563326568200929280)) (.node (.leaf 28948023172050634820815044990054473281632068117753517144657743302701329940480) (.leaf 57896045050018893104653851941997116650480783271452619488818439779452914237440))))))) (.node (.node (.node (.node (.node (.node (.leaf 455874367076048007158240146758491930993500160866554311503876787240072904705) (.leaf 906447869418653595628647239261380364156747363294981829387349335755915788290)) (.node (.leaf 1823393133310201477494512649128426189922118257878568002062596007777991131140) (.leaf 3625584020884237821529733319917171850862062483786438912166165848976022044680))) (.node (.node (.leaf 7293989846150680025800734206498233902034023517594667689827930075273315221520) (.leaf 14503165856881003307115416704192741916491229009354127346106044798725592711200)) (.node (.leaf 29174290024705065843201698380654313967299560722757134254745442837818440155200) (.leaf 58009344118890305339389420182855694766029622862710272921124351656628051771520)))) (.node (.node (.node (.leaf 906447869418653597185656769215811860769382447911105230906511594330245300480) (.leaf 455874367076048010290649083005399390714195153932849816134947315316775191040)) (.node (.leaf 3625584020884237821918963429120827126173702322977505615257050370511569290240) (.leaf 1823393133310201478277570073549953141434905493416501408674572348347536967680))) (.node (.node (.leaf 14503165856881003307212729799453790445907868178747335348244466555926530232320) (.leaf 7293989846150680025996509764287193738773797594602263316177274634051579289600)) (.node (.leaf 58009344118890305339413747064590652526602024941150954941228398129709125222400) (.leaf 29174290024705065843250639469499051824199157030171262255820906411615402885120))))) (.node (.node (.node (.node (.leaf 1823393133310201478277570073549953141434905493416501408674572348347536967680) (.leaf 3625584020884237821918963429120827126173702322977505615257050370511569290240)) (.node (.leaf 455874367076048010290649083005399390714195153932849816134947315316775191040) (.leaf 906447869418653597185656769215811860769382447911105230906511594330245300480))) (.node (.node (.leaf 29174290024705065843250639469499051824199157030171262255820906411615402885120) (.leaf 58009344118890305339413747064590652526602024941150954941228398129709125222400)) (.node (.leaf 7293989846150680025996509764287193738773797594602263316177274634051579289600) (.leaf 14503165856881003307212729799453790445907868178747335348244466555926530232320)))) (.node (.node (.node (.leaf 3625584020884237821529733319917171850862062483786438912166165848976022044680) (.leaf 1823393133310201477494512649128426189922118257878568002062596007777991131140)) (.node (.leaf 906447869418653595628647239261380364156747363294981829387349335755915788290) (.leaf 455874367076048007158240146758491930993500160866554311503876787240072904705))) (.node (.node (.leaf 58009344118890305339389420182855694766029622862710272921124351656628051771520) (.leaf 29174290024705065843201698380654313967299560722757134254745442837818440155200)) (.node (.leaf 14503165856881003307115416704192741916491229009354127346106044798725592711200) (.leaf 7293989846150680025800734206498233902034023517594667689827930075273315221520)))))) (.node (.node (.node (.node (.node (.leaf 7293989846150680025996509764287193738773797594602263316177274634051579289600) (.leaf 14503165856881003307212729799453790445907868178747335348244466555926530232320)) (.node (.leaf 29174290024705065843250639469499051824199157030171262255820906411615402885120) (.leaf 58009344118890305339413747064590652526602024941150954941228398129709125222400))) (.node (.node (.leaf 455874367076048010290649083005399390714195153932849816134947315316775191040) (.leaf 906447869418653597185656769215811860769382447911105230906511594330245300480)) (.node (.leaf 1823393133310201478277570073549953141434905493416501408674572348347536967680) (.leaf 3625584020884237821918963429120827126173702322977505615257050370511569290240)))) (.node (.node (.node (.leaf 14503165856881003307115416704192741916491229009354127346106044798725592711200) (.leaf 7293989846150680025800734206498233902034023517594667689827930075273315221520)) (.node (.leaf 58009344118890305339389420182855694766029622862710272921124351656628051771520) (.leaf 29174290024705065843201698380654313967299560722757134254745442837818440155200))) (.node (.node (.leaf 906447869418653595628647239261380364156747363294981829387349335755915788290) (.leaf 455874367076048007158240146758491930993500160866554311503876787240072904705)) (.node (.leaf 3625584020884237821529733319917171850862062483786438912166165848976022044680) (.leaf 1823393133310201477494512649128426189922118257878568002062596007777991131140))))) (.node (.node (.node (.node (.leaf 29174290024705065843201698380654313967299560722757134254745442837818440155200) (.leaf 58009344118890305339389420182855694766029622862710272921124351656628051771520)) (.node (.leaf 7293989846150680025800734206498233902034023517594667689827930075273315221520) (.leaf 14503165856881003307115416704192741916491229009354127346106044798725592711200))) (.node (.node (.leaf 1823393133310201477494512649128426189922118257878568002062596007777991131140) (.leaf 3625584020884237821529733319917171850862062483786438912166165848976022044680)) (.node (.leaf 455874367076048007158240146758491930993500160866554311503876787240072904705) (.leaf 906447869418653595628647239261380364156747363294981829387349335755915788290)))) (.node (.node (.node (.leaf 58009344118890305339413747064590652526602024941150954941228398129709125222400) (.leaf 29174290024705065843250639469499051824199157030171262255820906411615402885120)) (.node (.leaf 14503165856881003307212729799453790445907868178747335348244466555926530232320) (.leaf 7293989846150680025996509764287193738773797594602263316177274634051579289600))) (.node (.node (.leaf 3625584020884237821918963429120827126173702322977505615257050370511569290240) (.leaf 1823393133310201478277570073549953141434905493416501408674572348347536967680)) (.node (.leaf 906447869418653597185656769215811860769382447911105230906511594330245300480) (.leaf 455874367076048010290649083005399390714195153932849816134947315316775191040)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 113299068871412234760088181205164635132923242684505670915065979833698762880) (.leaf 226266852654431022435693253753923640840082670752231223070857488683691442240)) (.node (.leaf 29152976779467949883645723704817266221737714665688362769117405592957227040) (.leaf 56980817944415236514432414190323260505589625228462368967807461980972785680))) (.node (.node (.leaf 7081205231780552454855723035095992996681755738549113680867145308298150920) (.leaf 14141685004560732855369295802343839652283092015673466455916405555789367300)) (.node (.leaf 1822064405546443968223814628586906087429366829985550959397229767325909250) (.leaf 3561302799941401080253450686761159053248325641569953762251474969546719745)))) (.node (.node (.node (.leaf 28948023172050634820765906352591045228357955359236876017548346600044597641280) (.leaf 57896045050018893104629138943038901372225966328572905237757573601508592730240)) (.node (.leaf 7237009028206264789285917919403105031803015965133688686938147377392419610640) (.leaf 14474012880101535357231004358207697128950024563845100364670076841715986075680))) (.node (.node (.leaf 1809251448305640744637562967288146419487234444577761367731073582141519497220) (.leaf 3618502815652457269071788660551809057152824043767001544986399890329196168200)) (.node (.leaf 452313064276106606071844741241182275244579133773386345374324275296147341825) (.leaf 904625805013107151648157473972323876062901976890450811249827154833833459970))))) (.node (.node (.node (.node (.leaf 14474012880101535357231004358207697128950024563845100364670076841715986075680) (.leaf 7237009028206264789285917919403105031803015965133688686938147377392419610640)) (.node (.leaf 57896045050018893104629138943038901372225966328572905237757573601508592730240) (.leaf 28948023172050634820765906352591045228357955359236876017548346600044597641280))) (.node (.node (.leaf 904625805013107151648157473972323876062901976890450811249827154833833459970) (.leaf 452313064276106606071844741241182275244579133773386345374324275296147341825)) (.node (.leaf 3618502815652457269071788660551809057152824043767001544986399890329196168200) (.leaf 1809251448305640744637562967288146419487234444577761367731073582141519497220)))) (.node (.node (.node (.leaf 56980817944415236514432414190323260505589625228462368967807461980972785680) (.leaf 29152976779467949883645723704817266221737714665688362769117405592957227040)) (.node (.leaf 226266852654431022435693253753923640840082670752231223070857488683691442240) (.leaf 113299068871412234760088181205164635132923242684505670915065979833698762880))) (.node (.node (.leaf 3561302799941401080253450686761159053248325641569953762251474969546719745) (.leaf 1822064405546443968223814628586906087429366829985550959397229767325909250)) (.node (.leaf 14141685004560732855369295802343839652283092015673466455916405555789367300) (.leaf 7081205231780552454855723035095992996681755738549113680867145308298150920)))))) (.node (.node (.node (.node (.node (.leaf 3618502815652457269071788660551809057152824043767001544986399890329196168200) (.leaf 1809251448305640744637562967288146419487234444577761367731073582141519497220)) (.node (.leaf 904625805013107151648157473972323876062901976890450811249827154833833459970) (.leaf 452313064276106606071844741241182275244579133773386345374324275296147341825))) (.node (.node (.leaf 57896045050018893104629138943038901372225966328572905237757573601508592730240) (.leaf 28948023172050634820765906352591045228357955359236876017548346600044597641280)) (.node (.leaf 14474012880101535357231004358207697128950024563845100364670076841715986075680) (.leaf 7237009028206264789285917919403105031803015965133688686938147377392419610640)))) (.node (.node (.node (.leaf 14141685004560732855369295802343839652283092015673466455916405555789367300) (.leaf 7081205231780552454855723035095992996681755738549113680867145308298150920)) (.node (.leaf 3561302799941401080253450686761159053248325641569953762251474969546719745) (.leaf 1822064405546443968223814628586906087429366829985550959397229767325909250))) (.node (.node (.leaf 226266852654431022435693253753923640840082670752231223070857488683691442240) (.leaf 113299068871412234760088181205164635132923242684505670915065979833698762880)) (.node (.leaf 56980817944415236514432414190323260505589625228462368967807461980972785680) (.leaf 29152976779467949883645723704817266221737714665688362769117405592957227040))))) (.node (.node (.node (.node (.leaf 1822064405546443968223814628586906087429366829985550959397229767325909250) (.leaf 3561302799941401080253450686761159053248325641569953762251474969546719745)) (.node (.leaf 7081205231780552454855723035095992996681755738549113680867145308298150920) (.leaf 14141685004560732855369295802343839652283092015673466455916405555789367300))) (.node (.node (.leaf 29152976779467949883645723704817266221737714665688362769117405592957227040) (.leaf 56980817944415236514432414190323260505589625228462368967807461980972785680)) (.node (.leaf 113299068871412234760088181205164635132923242684505670915065979833698762880) (.leaf 226266852654431022435693253753923640840082670752231223070857488683691442240)))) (.node (.node (.node (.leaf 452313064276106606071844741241182275244579133773386345374324275296147341825) (.leaf 904625805013107151648157473972323876062901976890450811249827154833833459970)) (.node (.leaf 1809251448305640744637562967288146419487234444577761367731073582141519497220) (.leaf 3618502815652457269071788660551809057152824043767001544986399890329196168200))) (.node (.node (.leaf 7237009028206264789285917919403105031803015965133688686938147377392419610640) (.leaf 14474012880101535357231004358207697128950024563845100364670076841715986075680)) (.node (.leaf 28948023172050634820765906352591045228357955359236876017548346600044597641280) (.leaf 57896045050018893104629138943038901372225966328572905237757573601508592730240))))))) (.node (.node (.node (.node (.node (.node (.leaf 6141954830548496698352090167510913635713078182757269505) (.leaf 12265950660469582011743641323628096416930797979160281090)) (.node (.leaf 1580386037935930793317662922804628029184724426907713540) (.leaf 3088936330266800733865951955793133564848064638402691080))) (.node (.node (.leaf 383872904805609768288146528042885686763797295403106320) (.leaf 766622280227521404708678512350119267214176234627924000)) (.node (.leaf 98774309345098272993758334486111907694379769618497600) (.leaf 193058611628759011681572986170218505107629577487777920)))) (.node (.node (.node (.leaf 1569275480614901078624378725939751497936093056553489793280) (.leaf 3138550891077455956419047083233806418266783606259459555840)) (.node (.leaf 392319045533922076045505791146859836655732586173949936640) (.leaf 784637810459462882306104898460738034641161064996453550080))) (.node (.node (.leaf 98079717541276050821347847905558121405635933435565445120) (.leaf 196159430693765446508062223535638512036108356073667174400)) (.node (.leaf 24519940346586519584083651426852238609154102658561228800) (.leaf 49039863154082955172590065748614112983157953566581227520))))) (.node (.node (.node (.node (.leaf 784637810459462882306104898460738034641161064996453550080) (.leaf 392319045533922076045505791146859836655732586173949936640)) (.node (.leaf 3138550891077455956419047083233806418266783606259459555840) (.leaf 1569275480614901078624378725939751497936093056553489793280))) (.node (.node (.leaf 49039863154082955172590065748614112983157953566581227520) (.leaf 24519940346586519584083651426852238609154102658561228800)) (.node (.leaf 196159430693765446508062223535638512036108356073667174400) (.leaf 98079717541276050821347847905558121405635933435565445120)))) (.node (.node (.node (.leaf 3088936330266800733865951955793133564848064638402691080) (.leaf 1580386037935930793317662922804628029184724426907713540)) (.node (.leaf 12265950660469582011743641323628096416930797979160281090) (.leaf 6141954830548496698352090167510913635713078182757269505))) (.node (.node (.leaf 193058611628759011681572986170218505107629577487777920) (.leaf 98774309345098272993758334486111907694379769618497600)) (.node (.leaf 766622280227521404708678512350119267214176234627924000) (.leaf 383872904805609768288146528042885686763797295403106320)))))) (.node (.node (.node (.node (.node (.leaf 196159430693765446508062223535638512036108356073667174400) (.leaf 98079717541276050821347847905558121405635933435565445120)) (.node (.leaf 49039863154082955172590065748614112983157953566581227520) (.leaf 24519940346586519584083651426852238609154102658561228800))) (.node (.node (.leaf 3138550891077455956419047083233806418266783606259459555840) (.leaf 1569275480614901078624378725939751497936093056553489793280)) (.node (.leaf 784637810459462882306104898460738034641161064996453550080) (.leaf 392319045533922076045505791146859836655732586173949936640)))) (.node (.node (.node (.leaf 766622280227521404708678512350119267214176234627924000) (.leaf 383872904805609768288146528042885686763797295403106320)) (.node (.leaf 193058611628759011681572986170218505107629577487777920) (.leaf 98774309345098272993758334486111907694379769618497600))) (.node (.node (.leaf 12265950660469582011743641323628096416930797979160281090) (.leaf 6141954830548496698352090167510913635713078182757269505)) (.node (.leaf 3088936330266800733865951955793133564848064638402691080) (.leaf 1580386037935930793317662922804628029184724426907713540))))) (.node (.node (.node (.node (.leaf 98774309345098272993758334486111907694379769618497600) (.leaf 193058611628759011681572986170218505107629577487777920)) (.node (.leaf 383872904805609768288146528042885686763797295403106320) (.leaf 766622280227521404708678512350119267214176234627924000))) (.node (.node (.leaf 1580386037935930793317662922804628029184724426907713540) (.leaf 3088936330266800733865951955793133564848064638402691080)) (.node (.leaf 6141954830548496698352090167510913635713078182757269505) (.leaf 12265950660469582011743641323628096416930797979160281090)))) (.node (.node (.node (.leaf 24519940346586519584083651426852238609154102658561228800) (.leaf 49039863154082955172590065748614112983157953566581227520)) (.node (.leaf 98079717541276050821347847905558121405635933435565445120) (.leaf 196159430693765446508062223535638512036108356073667174400))) (.node (.node (.leaf 392319045533922076045505791146859836655732586173949936640) (.leaf 784637810459462882306104898460738034641161064996453550080)) (.node (.leaf 1569275480614901078624378725939751497936093056553489793280) (.leaf 3138550891077455956419047083233806418266783606259459555840)))))))))
def bRowTree : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 105165395101626508040960083028812758389571808118045545731673057519064060586113) (.leaf 96007392487432813279613381047094691434325198192939320748608441619757923619906)) (.node (.leaf 80575544084760860373291499991117058875871072161071623412591148134176801337892) (.leaf 51153925692274672868833499332891044434982367006508605055612530319530132599064))) (.node (.node (.leaf 64270997519338968275758561567116995429295685829712150644223022774627649621528) (.leaf 34891949100847279818138697037433574378435030742328240500533915790561311018276)) (.node (.leaf 19566525633161574528912156302812425295051029878408313697740399381431014075202) (.leaf 10632015382438999763465668995942973637451682805992406834445715342671610320769)))) (.node (.node (.node (.leaf 58758428206744498362124427707395561387932693195547501712920504662753053409768) (.leaf 30227518143233874486484275325717264477341217355576177514206381200050325635796)) (.node (.leaf 16598293739679133686103277686562393587345769698477385022295802474355750544562) (.leaf 11056142794302905560790935970353513272948626395701727991233479122822040590449))) (.node (.node (.leaf 11107181205483365139577674047315790058815746297611223341323842235203762722958) (.leaf 16420539273154084808259810590935153746912007281482246044394882669164235531341)) (.node (.leaf 29930087402216713492865008601350892863150070341000152887817713407205117346347) (.leaf 58390599657202565535695867083770876965648967005923897293303749818346849075479))))) (.node (.node (.node (.node (.leaf 58390599635191065957449294239335694153961281267787375318799873485907714735848) (.leaf 29930087384469336751806833998083983516458936092889281205923998498221738606036)) (.node (.leaf 16420539262592530479583605241026298457086940967062626729495096978851596917682) (.leaf 11107181208622244004667993589633796446159298327394084651298718168112218826609))) (.node (.node (.leaf 11056142791333671145033038031433668267719346831106118276612331551122886551438) (.leaf 16598293750390663542450174598895710388895047902410371689609753817331685186381)) (.node (.leaf 30227518161082054451058816388974385659781412054015705941165354990331985313067) (.leaf 58758428228753539325163284296709031715821621361724788157056935656623936994839)))) (.node (.node (.node (.leaf 10632015382036749444120019497317270402536241855850249448943811354277469284478) (.leaf 19566525646045191491984876090155416983825467271224598831331859192382039053501)) (.node (.leaf 34891949120077716753960214017850235027749514637746653263228583033767506129627) (.leaf 64270997541150587861033702244249133556270407638677439960582344799126604050919))) (.node (.node (.leaf 51153925714062339435620915500974655579274552627484113446705747627232782618343) (.leaf 80575544104074719890742678192702727292459216573282031811557421460018401463771)) (.node (.leaf 96007392500456018522838702283720478298042691301971915412198925469970170850237) (.leaf 105165395101396884647956999819536784098816714177898706048951011662063975470974)))))) (.node (.node (.node (.node (.node (.leaf 58389157111336249815312165716381054316072194821301772301549388236502694002408) (.leaf 29928924323157347232903926684857936134875721216558419827651937195129021775316)) (.node (.leaf 16419847130443004346234949914250092193268627169977668008918878768001145625522) (.leaf 11107386936836049711970747019253600520447365658269140935983683741555127478129))) (.node (.node (.leaf 11055948224367475916412415373647516255645309099888023504423706660081414694798) (.leaf 16598995749730106185938104955843696012061996562960180442972592051754421181261)) (.node (.leaf 30228687854439725558743859378217530643549774953331138652949734669924106616107) (.leaf 58759870590851143721232555851955937465852533466186377239343705823675313716759)))) (.node (.node (.node (.leaf 10631989042570770126070643255574569762963519829606647039018872111025769408638) (.leaf 19567369991730970675186938029909399922185836912906670352763969898011505185981)) (.node (.leaf 34893209397473965659645158923424469212095509070509889554693408831400273883867) (.leaf 64272426962671252571674416382877312277647372381217914245771908377886459851239))) (.node (.node (.leaf 51155353571929957267605678951761404784689165397125786360579398743240746307303) (.leaf 80576809827297097580712141011104009101363747187520403913467321696890517605851)) (.node (.leaf 96008245958464726067863373404343481519080215544340105269920319148188249631677) (.leaf 105165380031016656972634992328099558246696804645994741108164889822782808397694))))) (.node (.node (.node (.node (.leaf 10626709206529833581704186560119621435474822782315246435110383923517106689918) (.leaf 19783843265828805713374223001308334110298471888554084387889090850970827762621)) (.node (.leaf 35215279390705560629473370960508747719900229009255898856165754835758333709787) (.leaf 64636735643598475788051204417321069069080972704771597074078707870273377504999))) (.node (.node (.leaf 51519662252833413870307876520028607566068109191740192395334226629467906666983) (.leaf 80898879820611465929200133637285941230393305382227342737310327433046352835291)) (.node (.leaf 96224719232701063096085340747598885627856193740357787515744860840492364715197) (.leaf 105160100195147003954406101406123912957188218445196749119855093555528948246654)))) (.node (.node (.node (.leaf 57032218624456023004756363512992713259572800944570835063458906514793919577623) (.leaf 85563401365027896715154083416303549566495224938317449565882729609397421325611)) (.node (.leaf 99193093476873972509936334898179529162002763614962785086145678239602044558157) (.leaf 104736141015917288286494243699558641843849186312829509384379226720510100891534))) (.node (.node (.leaf 104684702297340601938231495877569674830898625814988086959987734466892201977713) (.leaf 99372242117434155998713491105796276345037474314341532150405702984960933878706)) (.node (.leaf 85863164931905827503305958654790978021276077494703669901129701708067246030292) (.leaf 57402932147991452204305132299051130697733736946255569087521729997764294508264))))))) (.node (.node (.node (.node (.node (.node (.leaf 105165395101626508040960083028812758389293983845746705061791342995433510606718) (.leaf 96007392487432813279613381047094691434101199822329482224446812052129734929341)) (.node (.leaf 80575544084760860373291499991117058875737774043562218996975844316109853248987) (.leaf 51153925692274672868833499332891044435021993620061283765642955919363924725479))) (.node (.node (.leaf 64270997519338968275758561567116995429258217224104608051051332140527374135783) (.leaf 34891949100847279818138697037433574378570236663963055106415637476885425992411)) (.node (.leaf 19566525633161574528912156302812425295276310543594247595687654073625495262397) (.leaf 10632015382438999763465668995942973637729475802813781763503390229117616580734)))) (.node (.node (.node (.leaf 58758428206744498362124427707395561387927624560367314620281701966788174118423) (.leaf 30227518143233874486484275325717264477503838338413367873884369556025882361131)) (.node (.leaf 16598293739679133686103277686562393587588496062776914675449646077353836993357) (.leaf 11056142794302905560790935970353513273223926595639728425760169791436015331214))) (.node (.node (.leaf 11107181205483365139577674047315790059090746520729135899284528156008410310513) (.leaf 16420539273154084808259810590935153747155778392637943819382053152463771720626)) (.node (.leaf 29930087402216713492865008601350892863314439464616476045414832879724684033492) (.leaf 58390599657202565535695867083770876965646060272653998690399257201421603405544))))) (.node (.node (.node (.node (.leaf 58390599635191065957449294239335694153958374534646848682932160921070183809303) (.leaf 29930087384469336751806833998083983516623305216609914069026261688034199945771)) (.node (.leaf 16420539262592530479583605241026298457330712078280399741728575244931708953677) (.leaf 11107181208622244004667993589633796446434298550493548537390258370211465336974))) (.node (.node (.leaf 11056142791333671145033038031433668267994647031061570302548974841551896647793) (.leaf 16598293750390663542450174598895710389137774266646944628589597189573655078066)) (.node (.leaf 30227518161082054451058816388974385659944033036747994127239258803326169203412) (.leaf 58758428228753539325163284296709031715816552726415243547822790489685696086504)))) (.node (.node (.node (.leaf 10632015382036749444120019497317270402814034852673988592891522601200165263233) (.leaf 19566525646045191491984876090155416984050747936334809634487862994408011672386)) (.node (.leaf 34891949120077716753960214017850235027884720559268441519200792450683798113572) (.leaf 64270997541150587861033702244249133556232939032941700189386775698165417807384))) (.node (.node (.leaf 51153925714062339435620915500974655579314179240908735761901882070068767060248) (.leaf 80575544104074719890742678192702727292325918455659110732165421983020409336356)) (.node (.leaf 96007392500456018522838702283720478297818692931285533367072243102971252233282) (.leaf 105165395101396884647956999819536784098538889905601214984075755989896717199489)))))) (.node (.node (.node (.node (.node (.leaf 58389157111336249815312165716381054316069296566554456979505258521060840669463) (.leaf 29928924323157347232903926684857936135040097176139062208941786826075894071851)) (.node (.leaf 16419847130443004346234949914250092193512402349182599973435102142058442531917) (.leaf 11107386936836049711970747019253600520722364672206839155231862126999760279694))) (.node (.node (.leaf 11055948224367475916412415373647516255920610443405323625971481156223482992753) (.leaf 16598995749730106185938104955843696012304718801215464402928153109244787565746)) (.node (.leaf 30228687854439725558743859378217530643712389061223756155321248345427303088852) (.leaf 58759870590851143721232555851955937465847456353434344759347314482862287323624)))) (.node (.node (.node (.leaf 10631989042570770126070643255574569763241312981239853494787572021933730436993) (.leaf 19567369991730970675186938029909399922411112615398962282919416926900818553666)) (.node (.leaf 34893209397473965659645158923424469212230707584786879012614689819125997522212) (.leaf 64272426962671252571674416382877312277609895374097562048721027144721856826904))) (.node (.node (.leaf 51155353571929957267605678951761404784728783618356122866179808917241937686808) (.leaf 80576809827297097580712141011104009101230441630644994786292725714831922803236)) (.node (.leaf 96008245958464726067863373404343481518856212157478383726004447287042416301122) (.leaf 105165380031016656972634992328099558246418980462272984155170834419978664929409))))) (.node (.node (.node (.node (.leaf 10626709206529833581704186560119621435752646966035649834978239866950045395073) (.leaf 19783843265828805713374223001308334110522475275492346269526071175872326128706)) (.node (.leaf 35215279390705560629473370960508747720033534566244822752784004059366698103332) (.leaf 64636735643598475788051204417321069069041354483669317526381004959180347306264))) (.node (.node (.leaf 51519662252833413870307876520028607566105586198988741237888378409646084427288) (.leaf 80898879820611465929200133637285941230258106868063381550637634456020510199076)) (.node (.leaf 96224719232701063096085340747598885627630918037941221881776205205916823595842) (.leaf 105160100195147003954406101406123912956910425293561182396873376034283181315969)))) (.node (.node (.node (.leaf 57032218624456023004756363512992713259577878057452224987960764486523379876328) (.leaf 85563401365027896715154083416303549566332610830529736548049611054913385808596)) (.node (.leaf 99193093476873972509936334898179529161760041376770461289683898267669432116402) (.leaf 104736141015917288286494243699558641843573884969294761583680769731169541953649))) (.node (.node (.leaf 104684702297340601938231495877569674830623626801068841320588327303668898994318) (.leaf 99372242117434155998713491105796276344793699135074528412867921894482016216141)) (.node (.leaf 85863164931905827503305958654790978021111701535018720150209016925520580985387) (.leaf 57402932147991452204305132299051130697736635200873512401282159912303875686679)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 105165395101626508035835129780251450516008450413645745718563627694750021654398) (.leaf 96007392487432813275481340431527056837188014471344700524137304708341415226301)) (.node (.leaf 80575544084760860370832583731913813555537583891244099562328485493374198828507) (.leaf 51153925692274672869564481331605099030231943383293642352232760442364764262119))) (.node (.node (.leaf 64270997519338968275067387788675898624915184239351935891839642224186824421863) (.leaf 34891949100847279820632806071081028760261469185661766889904517908407713444571)) (.node (.leaf 19566525633161574533067851078252397130240852241211886448497200531516306019517) (.leaf 10632015382438999768590045313775687919843024933777354346914031405066898434174)))) (.node (.node (.node (.leaf 58758428206744498362030927891423649391478672795996552379275846238184394554903) (.leaf 30227518143233874489484102977130028450034144917177620907444709276441999752491)) (.node (.leaf 16598293739679133690580788808737807897626442276986060130218985004039030496077) (.leaf 11056142794302905565869328302050877458051713555326089658985811284774002157454))) (.node (.node (.leaf 11107181205483365144650532783384947970497973911394514535443858683583562049393) (.leaf 16420539273154084812756593890988114043934294140333959698416819925426425355186)) (.node (.leaf 29930087402216713495897083758321134774054213876640938006706433055793185209812) (.leaf 58390599657202565535642247319050520525917692988468938614457504639867221540584))))) (.node (.node (.node (.node (.leaf 58390599635191065957395674477001829280469877137591517843130008956905201762583) (.leaf 29930087384469336754838909156978399869220478086725926888913259009235694207531)) (.node (.leaf 16420539262592530484080388542224344768906670344019475657893325633168011371597) (.leaf 11107181208622244009740852325362636429371550038118938534560242140668311836814))) (.node (.node (.leaf 11056142791333671150111430363452957493240778035311949085082191442615902607473) (.leaf 16598293750390663546927685719909778305086255595174852706075502202247091791026)) (.node (.leaf 30227518161082054454058644038452046083223942516877003335871554456506630750932) (.leaf 58758428228753539325069784478350894716722682261269476289368374332524288967144)))) (.node (.node (.node (.leaf 10632015382036749449244395815193596751939338095511225262926626729117477181313) (.leaf 19566525646045191496140570864198544268931835659202885831794697558714615540546)) (.node (.leaf 34891949120077716756454323049412721259209635509718739454039005072604818918692) (.leaf 64270997541150587860342528463443216217911637572316712940781703027733189004824))) (.node (.node (.leaf 51153925714062339436351897497326486632014058164741667627600686032838317928728) (.leaf 80575544104074719888283761931405469127335687929204242096497029778962818183716)) (.node (.leaf 96007392500456018518706661666740864959162557034381598174125451770343346984002) (.leaf 105165395101396884642832046571000372043408100032862413899300163002670168729729)))))) (.node (.node (.node (.node (.node (.leaf 58389157111336249815258702352796914825150123235366299770961396949649729880343) (.leaf 29928924323157347235936127943112471775383232434831817092972053361282934522411)) (.node (.leaf 16419847130443004350731808256566154834665841257510644597157631685417815516237) (.leaf 11107386936836049717043583449884805532639254114742196035610921084121813358734))) (.node (.node (.leaf 11055948224367475921490828800659549759223870641655803182175265753334822738033) (.leaf 16598995749730106190415539965936873217940107836190840397054224389193196643506)) (.node (.leaf 30228687854439725561743560209287238179079777502128382342303975806214017794772) (.leaf 58759870590851143721138899652385827123212714472437199990549395712907696767464)))) (.node (.node (.node (.leaf 10631989042570770131195022429181519800832989401649225187113952986783042508673) (.leaf 19567369991730970679342541259809842151940776030813919991853171393077112482626)) (.node (.leaf 34893209397473965662139131315437860699709617487166966213522177470668091837732) (.leaf 64272426962671252570983087623879584718023934498884886962955474258351470251544))) (.node (.node (.leaf 51155353571929957268336506139453028660105712077754062730227747870359979716888) (.leaf 80576809827297097578253087519820004211769633505588112679229086615052248527396)) (.node (.leaf 96008245958464726063731240255261151592912486002231481899818197585165453874242) (.leaf 105165380031016656967510040713497044494105695816005855002289636265756198430849))))) (.node (.node (.node (.node (.leaf 10626709206529833586829138174697166539956760698323166538386576909136723175553) (.leaf 19783843265828805717506356151802584057722786631833395677817792346554297472066)) (.node (.leaf 35215279390705560631932424453886730510007559220425765974336532574708412822052) (.leaf 64636735643598475787320377231991679122953464758396462576202167707676126900504))) (.node (.node (.leaf 51519662252833413870999205281391145836398447276422168684869754629670757830168) (.leaf 80898879820611465926706161247357553335595723554198306768287350536037456825636)) (.node (.leaf 96224719232701063091929737519095347003508922992304280768685992697689034468162) (.leaf 105160100195147003949281722232473423674094645309793077686265002195451279579009)))) (.node (.node (.node (.leaf 57032218624456023004850019714949047275034048712196859631429153681742355333608) (.leaf 85563401365027896712154382587168988209429417875747300712777937705518997062356)) (.node (.leaf 99193093476873972505458899889247761978933343039917725313012574498405465990322) (.leaf 104736141015917288281415830272224755468297786786793345732250382456844996581489))) (.node (.node (.leaf 104684702297340601933158659447278859836676710196228830814056323235108355577998) (.leaf 99372242117434155994216632762335191592510195993263104855688435925833077761101)) (.node (.leaf 85863164931905827500273757394612311028186726282830163511908834549432525668907) (.leaf 57402932147991452204358595660248777861544566209713536110827718417706423255319))))))) (.node (.node (.node (.node (.node (.node (.leaf 10626694135689687387735855228436457337539358524293658990805792604753218705278) (.leaf 19784696749883382148089644577160851016305968564905702039506194819204743113661)) (.node (.leaf 35216545152555335052738401276774094297865698891905868892758854543465071332827) (.leaf 64638163545041522554006503677082808822998414668794242977190101639664367472359))) (.node (.node (.leaf 51521091717977227148503597220012009228392269031896170740793694772186550727143) (.leaf 80900140136468915602938178937606879092873309558343982543656685357784364135131)) (.node (.leaf 96225563604154620890503133930435510722803851759242743692988703805540985525437) (.leaf 105160073854877195654980939694912219933149166735041834763455759339334725593214)))) (.node (.node (.node (.leaf 57033661030571697061540057117264258461796380504824198752821090008221003906583) (.leaf 85564571094082320934086882031557879403073218765625752772317254973207192190251)) (.node (.leaf 99193795497637061732990196199950099955400816024354974256058438955726706891597) (.leaf 104735946443013289857701656706637030394942970910376473945915233947039305361294))) (.node (.node (.leaf 104684908031832830278920452225302959882497010531128136946023223819591076079473) (.leaf 99371549964162110610814391117699793809091919414150906566027163882356746804146)) (.node (.leaf 85862001835099481927673901250366773079051401665383302875136210543508942142932) (.leaf 57401489580113629887928737689637387327355198410441524027904887133623759765224))))) (.node (.node (.node (.node (.leaf 57401489602125129466175310531686078572803014261189572832195602764484038263063) (.leaf 85862001852846858668732075851709507983885137455194004287424240872762229211691)) (.node (.leaf 99371549974723664939490596466463563084119543210403315369304350391827854730317) (.leaf 104684908028693951413830132683325271423623434404422161618775986081213727578254))) (.node (.node (.leaf 104735946445982524273459554645234950359753906430373162928408901167380477450353) (.leaf 99193795486925531876643299288778129547941002706229138394375921988281587934386)) (.node (.leaf 85564571076234140969512340970235861769883421166031272517494494336135307543252) (.leaf 57033661008562656098501200530337013136552371039680632359323904384868496081384)))) (.node (.node (.node (.leaf 105160073855279445974326589193494311101052853573305599632553127654807200798593) (.leaf 96225563591271003927430414144489363584112868341327467404482457668519394487106)) (.node (.leaf 80900140117238478667116661959275186593925143234400036329431710463007335992612) (.leaf 51521091696165607563228456545244691635395815699059590869875512435514996067864))) (.node (.node (.leaf 64638163523253855987219087511361421221216299887474274096656467206202505392408) (.leaf 35216545133241475535287223077282438726067594854059243022367005916819803517476)) (.node (.leaf 19784696736860176904864323341947042894331426001945347910483100556581840147522) (.leaf 10626694135919310780738938437687535810139708905075641205062798445369633597569)))))) (.node (.node (.node (.node (.node (.leaf 57402932125979945608312282655890993028122759685021579590540631003114598662423) (.leaf 85863164914158848187634857065575436077722376271228104565177859338435150627371)) (.node (.leaf 99372242106873191072839176752121753018360368228924987477757298790548814177357) (.leaf 104684702300480145706527401558803102320355731536960669784568669085512421087374))) (.node (.node (.leaf 104736141012948719502080156208028358093770812680467460735704695526963275110513) (.leaf 99193093487586089233155445042751034635087154591194439682421482563426874303666)) (.node (.leaf 85563401382876469861827424799400669674027593055619564194764463869290518561492) (.leaf 57032218646465051702432085356302080730062347305955396528905130097486030012904)))) (.node (.node (.node (.leaf 105160100194745425292375962579506388052159202112358132396544812716371894343553) (.leaf 96224719245585224744228443748878065701103932932334352117424541145341669681986)) (.node (.leaf 80898879839842229761431853693250047153425168664196608367999467297229721718052) (.leaf 51519662274644942852587897384808323135283527173876029273557054247980076469784))) (.node (.node (.leaf 64636735665386238155234478869234879193124654366656164803625130547399164326168) (.leaf 35215279410019097845317897488867903641633656716927860487417546392356346769956)) (.node (.leaf 19783843278851469359839744753426756260581502050270803683579544779761468036162) (.leaf 10626709206299538456060944295190863359442113033356465990192124903317088757889))))) (.node (.node (.node (.node (.leaf 105165380030786361836741846833990741313035399783596994101173029396987600431233) (.leaf 96008245971487389706064628856885323795323194646868906479978524840581076341826)) (.node (.leaf 80576809846610634791638560554801177343129119888225874168488349192147174273572) (.leaf 51155353593717719636250607776696228730356138128346381010957414627468943192344))) (.node (.node (.leaf 64272426984482781552571779727296762016834060381969846512029614332796480884248) (.leaf 34893209416704729496864823761330354517809459625606218457857584701178853346596)) (.node (.leaf 19567370004615132331641247489592560849986337375752848904764671385396460137282) (.leaf 10631989042169191474289262776214484179453132507483053076204417727558104651649)))) (.node (.node (.node (.leaf 58759870612860172418720965293738860578230858840562314483526021892759718298088) (.leaf 30228687872288298711416602421518919644003180897680976344530395513772191138516)) (.node (.leaf 16598995760442222918112085119440145874579363863915162522933105479236142245042) (.leaf 11055948221398907142155154736463152385247499222381966107935506771883547170929))) (.node (.node (.leaf 11107386939975593490412325561409048016868273483330978864830483388860338804878) (.leaf 16419847119882039429354352246352716261003563851644462921333359330454902416461)) (.node (.leaf 29928924305410367923297227614075596825247634342495350278487255918286750237227) (.leaf 58389157089324743219212389348439129991722520201309084614869121446271806177559)))))))))

theorem hRowTree_eq_perm : ∀ x < 256, tget hRowTree x = permMask x PIN_H := fun x hx =>
  beq_iff_eq.mp (check256_true (fun x => tget hRowTree x == permMask x PIN_H) rfl x hx)

theorem fRowTree_eq_perm : ∀ x < 256, tget fRowTree x = permMask x PIN_F := fun x hx =>
  beq_iff_eq.mp (check256_true (fun x => tget fRowTree x == permMask x PIN_F) rfl x hx)

theorem bRowTree_eq_perm : ∀ x < 256, tget bRowTree x = permMask x PIN_B := fun x hx =>
  beq_iff_eq.mp (check256_true (fun x => tget bRowTree x == permMask x PIN_B) rfl x hx)

theorem hRowTree_spec (x : Nat) (hx : x < 256) :
    tget hRowTree x < 2 ^ 256 ∧ ∀ y < 256, bitAt (tget hRowTree x) y = hBit (x ^^^ y) := by
  rw [hRowTree_eq_perm x hx]
  exact permMask_spec x PIN_H hx (by decide)

theorem fRowTree_spec (x : Nat) (hx : x < 256) :
    tget fRowTree x < 2 ^ 256 ∧ ∀ y < 256, bitAt (tget fRowTree x) y = fBit (x ^^^ y) := by
  rw [fRowTree_eq_perm x hx]
  exact permMask_spec x PIN_F hx (by decide)

theorem bRowTree_spec (x : Nat) (hx : x < 256) :
    tget bRowTree x < 2 ^ 256 ∧ ∀ y < 256, bitAt (tget bRowTree x) y = bBit (x ^^^ y) := by
  rw [bRowTree_eq_perm x hx]
  exact permMask_spec x PIN_B hx (by decide)

theorem sRowTree_spec (isRed : Bool) (x : Nat) (hx : x < 256) :
    let sTree := if isRed then hRowTree else bRowTree
    tget sTree x < 2 ^ 256 ∧ ∀ y < 256, bitAt (tget sTree x) y = sBit isRed (x ^^^ y) := by
  cases isRed with
  | true => exact hRowTree_spec x hx
  | false => exact bRowTree_spec x hx

def evalPairMask (isRed : Bool) (a b : Nat) : Nat :=
  let pref := wEntry isRed 0 a * wEntry isRed 0 b * wEntry isRed a b
  if pref == 0 then 0 else
  let sTree := if isRed then hRowTree else bRowTree
  let pw := if isRed then P_NUM else A_AMP
  let u0 := tget sTree 0; let ua := tget sTree a; let ub := tget sTree b
  let f0 := tget fRowTree 0; let fa := tget fRowTree a; let fb := tget fRowTree b
  let m0 := u0 &&& ua &&& ub
  let m1 := (f0 &&& ua &&& ub) ||| (u0 &&& fa &&& ub) ||| (u0 &&& ua &&& fb)
  let m2 := (f0 &&& fa &&& ub) ||| (f0 &&& ua &&& fb) ||| (u0 &&& fa &&& fb)
  let m3 := f0 &&& fa &&& fb
  let w0 := D_DEN * D_DEN * D_DEN
  let w1 := D_DEN * D_DEN * pw
  let w2 := D_DEN * pw * pw
  let w3 := pw * pw * pw
  let rowVal (c : Nat) : Nat :=
    let sc := tget sTree c; let fc := tget fRowTree c
    let r0 := if m0 == 0 then 0 else w0 * (D_DEN * pop256 (m0 &&& sc) + pw * pop256 (m0 &&& fc))
    let r1 := if m1 == 0 then 0 else w1 * (D_DEN * pop256 (m1 &&& sc) + pw * pop256 (m1 &&& fc))
    let r2 := if m2 == 0 then 0 else w2 * (D_DEN * pop256 (m2 &&& sc) + pw * pop256 (m2 &&& fc))
    let r3 := if m3 == 0 then 0 else w3 * (D_DEN * pop256 (m3 &&& sc) + pw * pop256 (m3 &&& fc))
    r0 + r1 + r2 + r3
  let s0 := foldMask256 m0 (fun c acc => acc + w0 * rowVal c) 0
  let s1 := foldMask256 m1 (fun c acc => acc + w1 * rowVal c) 0
  let s2 := foldMask256 m2 (fun c acc => acc + w2 * rowVal c) 0
  let s3 := foldMask256 m3 (fun c acc => acc + w3 * rowVal c) 0
  pref * (s0 + s1 + s2 + s3)

def innerPair (isRed : Bool) (a b : Nat) : Nat :=
  finSum 256 (fun c => finSum 256 (fun d => prod10 (wEntry isRed) 0 a b c d))

private theorem pair3_weight_decomp (D pw : Nat) (u0 f0 ua fa ub fb : Bool)
    (hd0 : (u0 && f0) = false) (hda : (ua && fa) = false) (hdb : (ub && fb) = false) :
    (D * (if u0 then 1 else 0) + pw * (if f0 then 1 else 0)) *
    (D * (if ua then 1 else 0) + pw * (if fa then 1 else 0)) *
    (D * (if ub then 1 else 0) + pw * (if fb then 1 else 0)) =
    (if (u0 && ua && ub) then D * D * D else 0) +
    (if ((f0 && ua && ub) || (u0 && fa && ub) || (u0 && ua && fb)) then D * D * pw else 0) +
    (if ((f0 && fa && ub) || (f0 && ua && fb) || (u0 && fa && fb)) then D * pw * pw else 0) +
    (if (f0 && fa && fb) then pw * pw * pw else 0) := by
  cases u0 <;> cases f0 <;> cases ua <;> cases fa <;> cases ub <;> cases fb <;>
    simp_all <;> ac_rfl

theorem evalPairMask_eq (isRed : Bool) (a b : Nat) (ha : a < 256) (hb : b < 256) :
    evalPairMask isRed a b = innerPair isRed a b := by
  unfold evalPairMask innerPair
  let pref := wEntry isRed 0 a * wEntry isRed 0 b * wEntry isRed a b
  let sTree := if isRed then hRowTree else bRowTree
  let pw := if isRed then P_NUM else A_AMP
  let u0 := tget sTree 0; let ua := tget sTree a; let ub := tget sTree b
  let f0 := tget fRowTree 0; let fa := tget fRowTree a; let fb := tget fRowTree b
  let m0 := u0 &&& ua &&& ub
  let m1 := (f0 &&& ua &&& ub) ||| (u0 &&& fa &&& ub) ||| (u0 &&& ua &&& fb)
  let m2 := (f0 &&& fa &&& ub) ||| (f0 &&& ua &&& fb) ||| (u0 &&& fa &&& fb)
  let m3 := f0 &&& fa &&& fb
  let w0 := D_DEN * D_DEN * D_DEN
  let w1 := D_DEN * D_DEN * pw
  let w2 := D_DEN * pw * pw
  let w3 := pw * pw * pw
  let rowVal (c : Nat) : Nat :=
    let sc := tget sTree c; let fc := tget fRowTree c
    let r0 := if m0 == 0 then 0 else w0 * (D_DEN * pop256 (m0 &&& sc) + pw * pop256 (m0 &&& fc))
    let r1 := if m1 == 0 then 0 else w1 * (D_DEN * pop256 (m1 &&& sc) + pw * pop256 (m1 &&& fc))
    let r2 := if m2 == 0 then 0 else w2 * (D_DEN * pop256 (m2 &&& sc) + pw * pop256 (m2 &&& fc))
    let r3 := if m3 == 0 then 0 else w3 * (D_DEN * pop256 (m3 &&& sc) + pw * pop256 (m3 &&& fc))
    r0 + r1 + r2 + r3
  change (if (pref == 0) = true then 0 else
    pref * (foldMask256 m0 (fun c acc => acc + w0 * rowVal c) 0 +
            foldMask256 m1 (fun c acc => acc + w1 * rowVal c) 0 +
            foldMask256 m2 (fun c acc => acc + w2 * rowVal c) 0 +
            foldMask256 m3 (fun c acc => acc + w3 * rowVal c) 0)) =
    finSum 256 (fun c => finSum 256 (fun d => prod10 (wEntry isRed) 0 a b c d))
  have hprod : ∀ c d, prod10 (wEntry isRed) 0 a b c d =
      pref * ((wEntry isRed 0 c * wEntry isRed a c * wEntry isRed b c) *
              (wEntry isRed 0 d * wEntry isRed a d * wEntry isRed b d * wEntry isRed c d)) := by
    intro c d; unfold prod10; dsimp only [pref]; ac_rfl
  simp only [hprod, finSum_mul_left]
  by_cases hp0 : pref = 0
  · simp [hp0]
  · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (pref * ·)
    have ⟨hu0_lt, hu0_bit⟩ := sRowTree_spec isRed 0 (by omega)
    have ⟨hua_lt, hua_bit⟩ := sRowTree_spec isRed a ha
    have ⟨hub_lt, hub_bit⟩ := sRowTree_spec isRed b hb
    have ⟨hf0_lt, hf0_bit⟩ := fRowTree_spec 0 (by omega)
    have ⟨hfa_lt, hfa_bit⟩ := fRowTree_spec a ha
    have ⟨hfb_lt, hfb_bit⟩ := fRowTree_spec b hb
    have hm0_lt : m0 < 2 ^ 256 := land_lt_pow_right hub_lt
    have hm1_lt : m1 < 2 ^ 256 := lor_lt_pow (lor_lt_pow (land_lt_pow_right hub_lt) (land_lt_pow_right hub_lt)) (land_lt_pow_right hfb_lt)
    have hm2_lt : m2 < 2 ^ 256 := lor_lt_pow (lor_lt_pow (land_lt_pow_right hub_lt) (land_lt_pow_right hfb_lt)) (land_lt_pow_right hfb_lt)
    have hm3_lt : m3 < 2 ^ 256 := land_lt_pow_right hfb_lt
    have htriple : ∀ z < 256,
        wEntry isRed 0 z * wEntry isRed a z * wEntry isRed b z =
        (if bitAt m0 z then w0 else 0) + (if bitAt m1 z then w1 else 0) +
        (if bitAt m2 z then w2 else 0) + (if bitAt m3 z then w3 else 0) := by
      intro z hz
      have hd0 := sBit_fBit_disj isRed (0 ^^^ z) (Nat.xor_lt_two_pow (n := 8) (by omega) hz)
      have hda := sBit_fBit_disj isRed (a ^^^ z) (Nat.xor_lt_two_pow (n := 8) ha hz)
      have hdb := sBit_fBit_disj isRed (b ^^^ z) (Nat.xor_lt_two_pow (n := 8) hb hz)
      rw [wEntry_eq_sf isRed 0 z (by omega) hz, wEntry_eq_sf isRed a z ha hz, wEntry_eq_sf isRed b z hb hz]
      have h3 := pair3_weight_decomp D_DEN pw
        (sBit isRed (0 ^^^ z)) (fBit (0 ^^^ z)) (sBit isRed (a ^^^ z)) (fBit (a ^^^ z))
        (sBit isRed (b ^^^ z)) (fBit (b ^^^ z)) hd0 hda hdb
      rw [h3]
      simp only [m0, m1, m2, m3, w0, w1, w2, w3, pw, u0, ua, ub, f0, fa, fb, sTree,
        bitAt_and, bitAt_or, hu0_bit z hz, hua_bit z hz, hub_bit z hz,
        hf0_bit z hz, hfa_bit z hz, hfb_bit z hz]
    have hrow : ∀ c < 256,
        rowVal c = finSum 256 (fun d => wEntry isRed 0 d * wEntry isRed a d * wEntry isRed b d * wEntry isRed c d) := by
      intro c hc
      have ⟨_, hsc_bit⟩ := sRowTree_spec isRed c hc
      have ⟨_, hfc_bit⟩ := fRowTree_spec c hc
      have hterm : ∀ m w,
          (if m == 0 then 0 else w * (D_DEN * pop256 (m &&& tget sTree c) + pw * pop256 (m &&& tget fRowTree c))) =
          finSum 256 (fun d => (if bitAt m d then w else 0) * wEntry isRed c d) := by
        intro m w
        by_cases hm0 : m = 0
        · subst hm0; simp [bitAt_zero, finSum_zero]
        · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte, pop256_eq]
          rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_mul_left]
          apply finSum_congr; intro d hd
          dsimp only [sTree]
          rw [wEntry_eq_sf isRed c d hc hd, ← hsc_bit d hd, ← hfc_bit d hd, bitAt_and, bitAt_and]
          cases bitAt m d <;> simp [pw, Nat.mul_add]
      dsimp only [rowVal]
      rw [hterm m0 w0, hterm m1 w1, hterm m2 w2, hterm m3 w3,
          ← finSum_add, ← finSum_add, ← finSum_add]
      apply finSum_congr; intro d hd
      rw [htriple d hd]; simp only [Nat.add_mul]
    rw [foldMask256_eq m0 hm0_lt, foldMask256_eq m1 hm1_lt, foldMask256_eq m2 hm2_lt, foldMask256_eq m3 hm3_lt]
    rw [← finSum_add, ← finSum_add, ← finSum_add]
    apply finSum_congr; intro c hc
    rw [htriple c hc, hrow c hc]
    simp only [Nat.add_mul]
    cases bitAt m0 c <;> cases bitAt m1 c <;> cases bitAt m2 c <;> cases bitAt m3 c <;> simp

/-! ### `evalC4AtPN`, `evalC4At`, and Exact Equivalence `evalC4At_eq` -/

def evalC4Chunk (isRed : Bool) (x0 : Nat) (zs : List Nat) (init : Nat × Nat) : Nat × Nat :=
  let sTree := if isRed then hRowTree else bRowTree
  let pw := if isRed then P_NUM else A_AMP
  let u0 := tget sTree x0; let f0 := tget fRowTree x0
  let d2 := D_DEN * D_DEN
  let d4 := d2 * d2
  let d3p := d2 * D_DEN * pw
  let d2p2 := d2 * pw * pw
  zs.foldl (fun acc1 z1 =>
    let x1 := x0 ^^^ z1
    let s01 := sigNeg x0 x1
    let u1 := tget sTree x1; let f1 := tget fRowTree x1
    fracList.foldl (fun acc3 z3 =>
      let x3 := x0 ^^^ z3
      if !bitAt u1 x3 then acc3 else
      let s30 := sigNeg x3 x0
      let u3 := tget sTree x3; let f3 := tget fRowTree x3
      let aUU := u0 &&& u1 &&& u3
      let aUF := u0 &&& ((u1 &&& f3) ||| (f1 &&& u3))
      let aFF := u0 &&& f1 &&& f3
      let bU  := u1 &&& u3 &&& u0
      let bF  := u1 &&& u3 &&& f0
      fracList.foldl (fun (ap, an) z2 =>
        let x2 := x1 ^^^ z2
        if !fBit (x2 ^^^ x3) || !bitAt u0 x2 then (ap, an) else
        let neg := (s01 != sigNeg x1 x2) != (sigNeg x2 x3 != s30)
        let u2 := tget sTree x2; let f2 := tget fRowTree x2
        let c0 := pop256 (aUU &&& u2)
        let c1 := pop256 (aUF &&& u2) + pop256 (bF &&& u2) + pop256 (bU &&& f2)
        let c2 := pop256 (aFF &&& u2) + pop256 (bF &&& f2)
        let term := d2 * (d4 * c0 + d3p * c1 + d2p2 * c2)
        if neg then (ap, an + term) else (ap + term, an)
      ) acc3
    ) acc1
  ) init

def evalC4AtPN (isRed : Bool) (x0 : Nat) : Nat × Nat :=
  evalC4Chunk isRed x0 fracList (0, 0)

def evalC4At (isRed : Bool) (x0 : Nat) : Int :=
  let (p, n) := evalC4AtPN isRed x0
  Int.ofNat p - Int.ofNat n

def R0Int (isRed : Bool) (x y : Nat) : Int := Int.ofNat (wEntry isRed x y)

def AUnit (x y : Nat) : Int :=
  if x < 256 && y < 256 && fBit (x ^^^ y) then
    if sigNeg x y then -1 else 1
  else 0

def ARed (x y : Nat) : Int := Int.ofNat A_AMP * AUnit x y

theorem AUnit_sym (x y : Nat) : AUnit x y = AUnit y x := by
  unfold AUnit
  by_cases hx : x < 256
  · by_cases hy : y < 256
    · by_cases hf : fBit (x ^^^ y) = true
      · have hf' : fBit (y ^^^ x) = true := by rw [Nat.xor_comm]; exact hf
        have hne := fBit_implies_side_ne x y hx hy hf
        simp [hx, hy, hf, hf', sigNeg_sym_of_side_ne x y hne]
      · have hf' : fBit (y ^^^ x) = false := by rw [Nat.xor_comm]; cases h : fBit (x ^^^ y) <;> simp_all
        have hf0 : fBit (x ^^^ y) = false := by cases h : fBit (x ^^^ y) <;> simp_all
        simp [hx, hy, hf0, hf']
    · simp [hy]
  · simp [hx]

theorem AUnit_bip (x y : Nat) (heq : parity8 (x &&& 73) = parity8 (y &&& 73)) :
    AUnit x y = 0 := by
  unfold AUnit
  by_cases hx : x < 256
  · by_cases hy : y < 256
    · have hf := side_eq_implies_fBit_false x y hx hy heq
      simp [hx, hy, hf]
    · simp [hy]
  · simp [hx]

theorem ARed_sym (x y : Nat) : ARed x y = ARed y x := by
  unfold ARed; rw [AUnit_sym]

theorem ARed_bip (x y : Nat) (heq : parity8 (x &&& 73) = parity8 (y &&& 73)) :
    ARed x y = 0 := by
  unfold ARed; rw [AUnit_bip x y heq, Int.mul_zero]

private theorem c4_apex_decomp (D pw : Nat) (u0 f0 u1 f1 u2 f2 u3 f3 : Bool)
    (hd0 : (u0 && f0) = false) (hd1 : (u1 && f1) = false)
    (hd2 : (u2 && f2) = false) (hd3 : (u3 && f3) = false)
    (hbip : ((f0 || f2) && (f1 || f3)) = false) :
    (D * (if u0 then 1 else 0) + pw * (if f0 then 1 else 0)) *
    (D * (if u1 then 1 else 0) + pw * (if f1 then 1 else 0)) *
    (D * (if u2 then 1 else 0) + pw * (if f2 then 1 else 0)) *
    (D * (if u3 then 1 else 0) + pw * (if f3 then 1 else 0)) =
    D * D * (D * D) * (if (u0 && u1 && u3 && u2) then 1 else 0) +
    D * D * D * pw *
      ((if (u0 && ((u1 && f3) || (f1 && u3)) && u2) then 1 else 0) +
       (if (u1 && u3 && f0 && u2) then 1 else 0) +
       (if (u1 && u3 && u0 && f2) then 1 else 0)) +
    D * D * pw * pw *
      ((if (u0 && f1 && f3 && u2) then 1 else 0) +
       (if (u1 && u3 && f0 && f2) then 1 else 0)) := by
  cases u0 <;> cases f0 <;> cases u1 <;> cases f1 <;> cases u2 <;> cases f2 <;> cases u3 <;> cases f3 <;>
    simp_all <;> ac_rfl

private def pnVal (p : Nat × Nat) : Int := Int.ofNat p.1 - Int.ofNat p.2

private def listSumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

private theorem listSumInt_foldl {α : Type} (f : α → Int) :
    ∀ (l : List α) (init : Int), l.foldl (fun acc x => acc + f x) init = init + listSumInt l f := by
  intro l
  induction l with
  | nil => intro init; simp [listSumInt]
  | cons x l ih =>
    intro init
    simp only [listSumInt, List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x)]; omega

private theorem foldl_pnVal {α : Type} (step : Nat × Nat → α → Nat × Nat) (delta : α → Int)
    (hstep : ∀ p x, pnVal (step p x) = pnVal p + delta x) :
    ∀ (l : List α) (init : Nat × Nat), pnVal (l.foldl step init) = pnVal init + listSumInt l delta := by
  intro l
  induction l with
  | nil => intro init; simp [listSumInt]
  | cons x l ih =>
    intro init
    simp only [List.foldl_cons, listSumInt]
    rw [ih (step init x), hstep init x, listSumInt_foldl delta l (0 + delta x)]; omega

private theorem listSumInt_fracList (h : Nat → Int) :
    listSumInt fracList h = finSumInt 256 (fun z => if fBit z then h z else 0) := by
  have hnd : fracList.Nodup := by decide
  have hcont_mem : ∀ (l : List Nat) (x : Nat), l.contains x = true → x ∈ l := by
    intro l x
    induction l with
    | nil => intro h; cases h
    | cons y ys ih =>
      intro hc
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with hxy | hmem
      · subst hxy; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hmem)
  have hall_in : ∀ z < 256, fBit z = true → z ∈ fracList := by
    intro z hz hf
    have hc := check256_true (fun z => !fBit z || fracList.contains z) rfl z hz
    simp only [hf, Bool.not_true, Bool.false_or] at hc
    exact hcont_mem fracList z hc
  have hall_f : ∀ z ∈ fracList, fBit z = true := by decide
  have hlt_f : ∀ z ∈ fracList, z < 256 := by decide
  have hpart : ∀ (l : List Nat), l.Nodup → (∀ z ∈ l, z < 256) →
      listSumInt l h = finSumInt 256 (fun z => if z ∈ l then h z else 0) := by
    intro l
    induction l with
    | nil => intro _ _; simp [listSumInt, finSumInt_zero]
    | cons a l ih =>
      intro hnd hlt
      have ⟨hanm, hlnd⟩ := List.nodup_cons.mp hnd
      have ha_lt : a < 256 := hlt a (List.mem_cons_self ..)
      have hl_lt : ∀ z ∈ l, z < 256 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
      simp only [listSumInt, List.foldl_cons]
      rw [listSumInt_foldl h l (0 + h a), ih hlnd hl_lt, Int.zero_add]
      have hsingle : h a = finSumInt 256 (fun z => if z = a then h z else 0) := by
        have hgen : ∀ n, a < n → h a = finSumInt n (fun z => if z = a then h z else 0) := by
          intro n
          induction n with
          | zero => intro h'; omega
          | succ k ihk =>
            intro hlt'
            simp only [finSumInt]
            by_cases hka : k = a
            · subst hka
              have hz : finSumInt k (fun z => if z = k then h z else 0) = 0 :=
                Eq.trans (finSumInt_congr (fun z hz => by simp [show z ≠ k by omega])) (finSumInt_zero k)
              rw [hz]; simp
            · rw [← ihk (by omega)]; simp [hka]
        exact hgen 256 ha_lt
      rw [hsingle, ← finSumInt_add]
      apply finSumInt_congr; intro z _
      simp only [List.mem_cons]
      by_cases hza : z = a
      · rw [hza]; simp [hanm]
      · simp [hza]
  rw [hpart fracList hnd hlt_f]
  apply finSumInt_congr; intro z hz
  by_cases hfz : fBit z = true
  · simp [hfz, hall_in z hz hfz]
  · have hnot : z ∉ fracList := fun hm => hfz (hall_f z hm)
    simp [hfz, hnot]

def c4UnitAt (isRed : Bool) (x0 : Nat) : Int :=
  finSumInt 256 (fun x1 => finSumInt 256 (fun x2 => finSumInt 256 (fun x3 =>
    finSumInt 256 (fun e => c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e))))

theorem evalC4At_eq (isRed : Bool) (x0 : Nat) (hx0 : x0 < 256) :
    evalC4At isRed x0 = c4UnitAt isRed x0 := by
  let sTree := if isRed then hRowTree else bRowTree
  let pw := if isRed then P_NUM else A_AMP
  let u0 := tget sTree x0; let f0 := tget fRowTree x0
  let d2 := D_DEN * D_DEN
  let d4 := d2 * d2
  let d3p := d2 * D_DEN * pw
  let d2p2 := d2 * pw * pw
  let innerDelta (x1 x3 z2 : Nat) : Int :=
    let x2 := x1 ^^^ z2
    if !fBit (x2 ^^^ x3) || !bitAt u0 x2 then 0 else
    let neg := (sigNeg x0 x1 != sigNeg x1 x2) != (sigNeg x2 x3 != sigNeg x3 x0)
    let u1 := tget sTree x1; let f1 := tget fRowTree x1
    let u3 := tget sTree x3; let f3 := tget fRowTree x3
    let aUU := u0 &&& u1 &&& u3
    let aUF := u0 &&& ((u1 &&& f3) ||| (f1 &&& u3))
    let aFF := u0 &&& f1 &&& f3
    let bU  := u1 &&& u3 &&& u0
    let bF  := u1 &&& u3 &&& f0
    let u2 := tget sTree x2; let f2 := tget fRowTree x2
    let c0 := pop256 (aUU &&& u2)
    let c1 := pop256 (aUF &&& u2) + pop256 (bF &&& u2) + pop256 (bU &&& f2)
    let c2 := pop256 (aFF &&& u2) + pop256 (bF &&& f2)
    let term := d2 * (d4 * c0 + d3p * c1 + d2p2 * c2)
    if neg then -(Int.ofNat term) else Int.ofNat term
  let midDelta (x1 z3 : Nat) : Int :=
    let x3 := x0 ^^^ z3
    if !bitAt (tget sTree x1) x3 then 0 else listSumInt fracList (innerDelta x1 x3)
  let outDelta (z1 : Nat) : Int :=
    listSumInt fracList (midDelta (x0 ^^^ z1))
  -- Step 1: Collapse all 3 nested `fracList.foldl` in `evalC4AtPN` via `foldl_pnVal`!
  have hfold : evalC4At isRed x0 = listSumInt fracList outDelta := by
    have hpn : evalC4At isRed x0 = pnVal (evalC4AtPN isRed x0) := rfl
    rw [hpn]; unfold evalC4AtPN evalC4Chunk
    have h1 := foldl_pnVal
      (fun acc1 z1 =>
        let x1 := x0 ^^^ z1
        let s01 := sigNeg x0 x1
        let u1 := tget sTree x1; let f1 := tget fRowTree x1
        fracList.foldl (fun acc3 z3 =>
          let x3 := x0 ^^^ z3
          if !bitAt u1 x3 then acc3 else
          let s30 := sigNeg x3 x0
          let u3 := tget sTree x3; let f3 := tget fRowTree x3
          let aUU := u0 &&& u1 &&& u3
          let aUF := u0 &&& ((u1 &&& f3) ||| (f1 &&& u3))
          let aFF := u0 &&& f1 &&& f3
          let bU  := u1 &&& u3 &&& u0
          let bF  := u1 &&& u3 &&& f0
          fracList.foldl (fun (ap, an) z2 =>
            let x2 := x1 ^^^ z2
            if !fBit (x2 ^^^ x3) || !bitAt u0 x2 then (ap, an) else
            let neg := (s01 != sigNeg x1 x2) != (sigNeg x2 x3 != s30)
            let u2 := tget sTree x2; let f2 := tget fRowTree x2
            let c0 := pop256 (aUU &&& u2)
            let c1 := pop256 (aUF &&& u2) + pop256 (bF &&& u2) + pop256 (bU &&& f2)
            let c2 := pop256 (aFF &&& u2) + pop256 (bF &&& f2)
            let term := d2 * (d4 * c0 + d3p * c1 + d2p2 * c2)
            if neg then (ap, an + term) else (ap + term, an)
          ) acc3
        ) acc1)
      outDelta
      (fun p z1 => by
        dsimp only [outDelta]
        exact foldl_pnVal _ (midDelta (x0 ^^^ z1)) (fun p3 z3 => by
          dsimp only [midDelta]
          cases hbit : bitAt (tget sTree (x0 ^^^ z1)) (x0 ^^^ z3) with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact foldl_pnVal _ (innerDelta (x0 ^^^ z1) (x0 ^^^ z3)) (fun p2 z2 => by
              rcases p2 with ⟨ap, an⟩
              dsimp only [innerDelta, pnVal]
              cases hskip : (!fBit (x0 ^^^ z1 ^^^ z2 ^^^ (x0 ^^^ z3)) || !bitAt u0 (x0 ^^^ z1 ^^^ z2)) with
              | true => simp
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases ((sigNeg x0 (x0 ^^^ z1) != sigNeg (x0 ^^^ z1) (x0 ^^^ z1 ^^^ z2)) !=
                       (sigNeg (x0 ^^^ z1 ^^^ z2) (x0 ^^^ z3) != sigNeg (x0 ^^^ z3) x0)) <;>
                  simp <;> omega) _ _) _ _)
      fracList (0, 0)
    rw [h1]; simp [pnVal]
  rw [hfold, listSumInt_fracList]
  -- Step 2: Re-index z1 -> x1 = x0^z1, z3 -> x3 = x0^z3, z2 -> x2 = x1^z2 via XOR involution!
  have hxor_inv : ∀ a < 256, (∀ i < 256, a ^^^ i < 256) ∧ (∀ i < 256, a ^^^ (a ^^^ i) = i) := fun a ha =>
    ⟨fun i hi => Nat.xor_lt_two_pow (n := 8) ha hi,
     fun i _ => by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩
  have ⟨hx0_lt, hx0_inv⟩ := hxor_inv x0 hx0
  rw [← finSumInt_involution 256 (fun y => x0 ^^^ y) hx0_lt hx0_inv]
  unfold c4UnitAt
  apply finSumInt_congr; intro x1 hx1
  dsimp only [outDelta]
  rw [hx0_inv x1 hx1]
  have ⟨hx1_lt, hx1_inv⟩ := hxor_inv x1 hx1
  rw [listSumInt_fracList]
  rw [← finSumInt_involution 256 (fun y => x0 ^^^ y) hx0_lt hx0_inv]
  -- Swap x3 and x2 on the RHS (`c4UnitAt` has x2 outside x3)!
  rw [finSumInt_swap 256 256]
  have h1_rhs : ∀ x3 < 256,
      (if fBit (x0 ^^^ x1) = true then
        (if fBit (x0 ^^^ x3) = true then midDelta x1 (x0 ^^^ x3) else 0)
      else 0) =
      finSumInt 256 (fun x2 => finSumInt 256 (fun e => c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e)) := by
    intro x3 hx3
    dsimp only [midDelta]
    rw [hx0_inv x3 hx3]
    by_cases hf01 : fBit (x0 ^^^ x1) = true
    · by_cases hf03 : fBit (x0 ^^^ x3) = true
      · have hf30 : fBit (x3 ^^^ x0) = true := by rw [Nat.xor_comm]; exact hf03
        have ⟨_, hu0_bit⟩ := sRowTree_spec isRed x0 hx0
        have ⟨_, hu1_bit⟩ := sRowTree_spec isRed x1 hx1
        have ⟨_, hu3_bit⟩ := sRowTree_spec isRed x3 hx3
        have ⟨_, hf0_bit⟩ := fRowTree_spec x0 hx0
        have ⟨_, hf1_bit⟩ := fRowTree_spec x1 hx1
        have ⟨_, hf3_bit⟩ := fRowTree_spec x3 hx3
        have hs01 := fBit_implies_side_ne x0 x1 hx0 hx1 hf01
        have hs03 := fBit_implies_side_ne x0 x3 hx0 hx3 hf03
        have hs13 : parity8 (x1 &&& 73) = parity8 (x3 &&& 73) := by
          cases h0 : parity8 (x0 &&& 73) <;> cases h1 : parity8 (x1 &&& 73) <;> cases h3 : parity8 (x3 &&& 73) <;> simp_all
        have hf13 : fBit (x1 ^^^ x3) = false := side_eq_implies_fBit_false x1 x3 hx1 hx3 hs13
        simp only [hf01, hf03, ↓reduceIte]
        by_cases hu13 : bitAt (tget sTree x1) x3 = true
        · simp only [hu13, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [listSumInt_fracList, ← finSumInt_involution 256 (fun y => x1 ^^^ y) hx1_lt hx1_inv]
          apply finSumInt_congr; intro x2 hx2
          dsimp only [innerDelta]
          rw [hx1_inv x2 hx2]
          by_cases hf12 : fBit (x1 ^^^ x2) = true
          · by_cases hf23 : fBit (x2 ^^^ x3) = true
            · have hs12 := fBit_implies_side_ne x1 x2 hx1 hx2 hf12
              have hs02 : parity8 (x0 &&& 73) = parity8 (x2 &&& 73) := by
                cases h0 : parity8 (x0 &&& 73) <;> cases h1 : parity8 (x1 &&& 73) <;> cases h2 : parity8 (x2 &&& 73) <;> simp_all
              have hf02 : fBit (x0 ^^^ x2) = false := side_eq_implies_fBit_false x0 x2 hx0 hx2 hs02
              have ⟨_, hu2_bit⟩ := sRowTree_spec isRed x2 hx2
              have ⟨_, hf2_bit⟩ := fRowTree_spec x2 hx2
              by_cases hu02 : bitAt u0 x2 = true
              · simp only [hf12, hf23, hu02, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                -- Compute exact sign product of the 4 AUnit edges!
                have hA4 : AUnit x0 x1 * AUnit x1 x2 * AUnit x2 x3 * AUnit x3 x0 =
                    if ((sigNeg x0 x1 != sigNeg x1 x2) != (sigNeg x2 x3 != sigNeg x3 x0)) then -1 else 1 := by
                  unfold AUnit
                  simp only [hx0, hx1, hx2, hx3, hf01, hf12, hf23, hf30, decide_true, Bool.and_self, ↓reduceIte]
                  cases sigNeg x0 x1 <;> cases sigNeg x1 x2 <;> cases sigNeg x2 x3 <;> cases sigNeg x3 x0 <;> rfl
                -- Compute diagonal weight R0Int x0 x2 * R0Int x1 x3 = d2!
                have hdiag : wEntry isRed x0 x2 * wEntry isRed x1 x3 = d2 := by
                  rw [wEntry_eq_sf isRed x0 x2 hx0 hx2, wEntry_eq_sf isRed x1 x3 hx1 hx3,
                      ← hu0_bit x2 hx2, ← hu1_bit x3 hx3]
                  change (D_DEN * (if bitAt u0 x2 then 1 else 0) + _) *
                         (D_DEN * (if bitAt (tget sTree x1) x3 then 1 else 0) + _) = d2
                  rw [hu02, hu13, hf02, hf13]; simp [d2]
                -- Compute apex sum over e < 256 via `pop256_eq` + `c4_apex_decomp`!
                have hapex :
                    d4 * pop256 (u0 &&& tget sTree x1 &&& tget sTree x3 &&& tget sTree x2) +
                    d3p * (pop256 (u0 &&& ((tget sTree x1 &&& tget fRowTree x3) ||| (tget fRowTree x1 &&& tget sTree x3)) &&& tget sTree x2) +
                           pop256 (tget sTree x1 &&& tget sTree x3 &&& f0 &&& tget sTree x2) +
                           pop256 (tget sTree x1 &&& tget sTree x3 &&& u0 &&& tget fRowTree x2)) +
                    d2p2 * (pop256 (u0 &&& tget fRowTree x1 &&& tget fRowTree x3 &&& tget sTree x2) +
                            pop256 (tget sTree x1 &&& tget sTree x3 &&& f0 &&& tget fRowTree x2)) =
                    finSum 256 (fun e => wEntry isRed e x0 * wEntry isRed e x1 * wEntry isRed e x2 * wEntry isRed e x3) := by
                  simp only [pop256_eq, ← finSum_add, ← finSum_mul_left]
                  apply finSum_congr; intro e he
                  rw [wEntry_sym isRed e x0, wEntry_sym isRed e x1, wEntry_sym isRed e x2, wEntry_sym isRed e x3,
                      wEntry_eq_sf isRed x0 e hx0 he, wEntry_eq_sf isRed x1 e hx1 he,
                      wEntry_eq_sf isRed x2 e hx2 he, wEntry_eq_sf isRed x3 e hx3 he]
                  have hd0 := sBit_fBit_disj isRed (x0 ^^^ e) (Nat.xor_lt_two_pow (n := 8) hx0 he)
                  have hd1 := sBit_fBit_disj isRed (x1 ^^^ e) (Nat.xor_lt_two_pow (n := 8) hx1 he)
                  have hd2 := sBit_fBit_disj isRed (x2 ^^^ e) (Nat.xor_lt_two_pow (n := 8) hx2 he)
                  have hd3 := sBit_fBit_disj isRed (x3 ^^^ e) (Nat.xor_lt_two_pow (n := 8) hx3 he)
                  have hbip : ((fBit (x0 ^^^ e) || fBit (x2 ^^^ e)) && (fBit (x1 ^^^ e) || fBit (x3 ^^^ e))) = false := by
                    by_cases hse : parity8 (e &&& 73) = parity8 (x0 &&& 73)
                    · have h0 := side_eq_implies_fBit_false x0 e hx0 he hse.symm
                      have h2 := side_eq_implies_fBit_false x2 e hx2 he (by rw [← hs02, hse])
                      simp [h0, h2]
                    · have hse1 : parity8 (e &&& 73) = parity8 (x1 &&& 73) := by
                        cases h0 : parity8 (x0 &&& 73) <;> cases h1 : parity8 (x1 &&& 73) <;> cases he' : parity8 (e &&& 73) <;> simp_all
                      have h1 := side_eq_implies_fBit_false x1 e hx1 he hse1.symm
                      have h3 := side_eq_implies_fBit_false x3 e hx3 he (by rw [← hs13, hse1])
                      simp [h1, h3]
                  have hdec := c4_apex_decomp D_DEN pw
                    (sBit isRed (x0 ^^^ e)) (fBit (x0 ^^^ e)) (sBit isRed (x1 ^^^ e)) (fBit (x1 ^^^ e))
                    (sBit isRed (x2 ^^^ e)) (fBit (x2 ^^^ e)) (sBit isRed (x3 ^^^ e)) (fBit (x3 ^^^ e))
                    hd0 hd1 hd2 hd3 hbip
                  rw [hdec]
                  simp only [d4, d3p, d2p2, d2, pw, u0, f0, sTree, bitAt_and, bitAt_or,
                    hu0_bit e he, hu1_bit e he, hu2_bit e he, hu3_bit e he,
                    hf0_bit e he, hf1_bit e he, hf2_bit e he, hf3_bit e he]
                rw [hapex]
                -- Now relate Int.ofNat (d2 * finSum ...) with sign to finSumInt of c4TermInt!
                have hinner : ∀ e, c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e =
                    (AUnit x0 x1 * AUnit x1 x2 * AUnit x2 x3 * AUnit x3 x0) *
                    Int.ofNat (d2 * (wEntry isRed e x0 * wEntry isRed e x1 * wEntry isRed e x2 * wEntry isRed e x3)) := by
                  intro e; unfold c4TermInt R0Int
                  rw [← hdiag]
                  have hnat : ∀ a b : Nat, Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := fun _ _ => rfl
                  simp only [hnat]; ac_rfl
                simp only [hinner, finSumInt_mul_left, ← finSum_ofNat, finSum_mul_left, hA4]
                cases ((sigNeg x0 x1 != sigNeg x1 x2) != (sigNeg x2 x3 != sigNeg x3 x0)) <;> simp
              · have hu02' : bitAt u0 x2 = false := by cases h : bitAt u0 x2 <;> simp_all
                simp only [hf12, hf23, hu02', Bool.not_false, Bool.or_true, ↓reduceIte]
                have hw02 : wEntry isRed x0 x2 = 0 := by
                  rw [wEntry_eq_sf isRed x0 x2 hx0 hx2, ← hu0_bit x2 hx2]
                  change D_DEN * (if bitAt u0 x2 then 1 else 0) + _ = 0
                  rw [hu02', hf02]; simp
                have hz : ∀ e, c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e = 0 := fun e => by
                  unfold c4TermInt R0Int; rw [hw02]; simp
                exact (Eq.trans (finSumInt_congr (fun e _ => hz e)) (finSumInt_zero 256)).symm
            · have hf23' : fBit (x2 ^^^ x3) = false := by cases h : fBit (x2 ^^^ x3) <;> simp_all
              simp only [hf12, hf23', Bool.not_false, Bool.true_or, ↓reduceIte]
              have hz : ∀ e, c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e = 0 := fun e => by
                unfold c4TermInt AUnit; simp [hf23']
              exact (Eq.trans (finSumInt_congr (fun e _ => hz e)) (finSumInt_zero 256)).symm
          · have hf12' : fBit (x1 ^^^ x2) = false := by cases h : fBit (x1 ^^^ x2) <;> simp_all
            simp only [hf12', Bool.false_eq_true, ↓reduceIte]
            have hz : ∀ e, c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e = 0 := fun e => by
              unfold c4TermInt AUnit; simp [hf12']
            exact (Eq.trans (finSumInt_congr (fun e _ => hz e)) (finSumInt_zero 256)).symm
        · have hu13' : bitAt (tget sTree x1) x3 = false := by cases h : bitAt (tget sTree x1) x3 <;> simp_all
          simp only [hu13', Bool.not_false, ↓reduceIte]
          have hw13 : wEntry isRed x1 x3 = 0 := by
            rw [wEntry_eq_sf isRed x1 x3 hx1 hx3, ← hu1_bit x3 hx3]
            change D_DEN * (if bitAt (tget sTree x1) x3 then 1 else 0) + _ = 0
            rw [hu13', hf13]; simp
          have hz : ∀ x2 e, c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e = 0 := fun x2 e => by
            unfold c4TermInt R0Int; rw [hw13]; simp
          exact (Eq.trans (finSumInt_congr (fun x2 _ => Eq.trans (finSumInt_congr (fun e _ => hz x2 e)) (finSumInt_zero 256))) (finSumInt_zero 256)).symm
      · have hf03' : fBit (x0 ^^^ x3) = false := by cases h : fBit (x0 ^^^ x3) <;> simp_all
        have hf30' : fBit (x3 ^^^ x0) = false := by rw [Nat.xor_comm]; exact hf03'
        simp only [hf01, hf03', Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ x2 e, c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e = 0 := fun x2 e => by
          unfold c4TermInt AUnit; simp [hf30']
        exact (Eq.trans (finSumInt_congr (fun x2 _ => Eq.trans (finSumInt_congr (fun e _ => hz x2 e)) (finSumInt_zero 256))) (finSumInt_zero 256)).symm
    · have hf01' : fBit (x0 ^^^ x1) = false := by cases h : fBit (x0 ^^^ x1) <;> simp_all
      simp only [hf01', Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ x2 e, c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e = 0 := fun x2 e => by
        unfold c4TermInt AUnit; simp [hf01']
      exact (Eq.trans (finSumInt_congr (fun x2 _ => Eq.trans (finSumInt_congr (fun e _ => hz x2 e)) (finSumInt_zero 256))) (finSumInt_zero 256)).symm
  by_cases hf01 : fBit (x0 ^^^ x1) = true
  · simp only [hf01, ↓reduceIte]
    apply finSumInt_congr; intro x3 hx3
    have h := h1_rhs x3 hx3; simp only [hf01, ↓reduceIte] at h; exact h
  · have hf01' : fBit (x0 ^^^ x1) = false := by cases h : fBit (x0 ^^^ x1) <;> simp_all
    simp only [hf01', Bool.false_eq_true, ↓reduceIte]
    exact (Eq.trans (finSumInt_congr (fun x3 hx3 => by
      have h := h1_rhs x3 hx3; simp only [hf01', Bool.false_eq_true, ↓reduceIte] at h; exact h.symm))
      (finSumInt_zero 256)).symm

/-! ## Section 6: Cayley Shift & 2-Stage Linear Involution BFS Orbit Reduction -/

def pairSumA (isRed : Bool) (a : Nat) : Nat :=
  finSum 256 (fun b => innerPair isRed a b)

theorem homK5_256_cayley (isRed : Bool) :
    homK5 256 (wEntry isRed) = 256 * finSum 256 (pairSumA isRed) := by
  unfold homK5 pairSumA innerPair
  have hshift : ∀ v0 < 256,
      finSum 256 (fun x1 => finSum 256 (fun x2 => finSum 256 (fun x3 => finSum 256 (fun x4 =>
        prod10 (wEntry isRed) v0 x1 x2 x3 x4)))) =
      finSum 256 (fun a => finSum 256 (fun b => finSum 256 (fun c => finSum 256 (fun d =>
        prod10 (wEntry isRed) 0 a b c d)))) := by
    intro v0 hv0
    have hlt : ∀ x < 256, x ^^^ v0 < 256 := fun x hx => Nat.xor_lt_two_pow (n := 8) hx hv0
    have hinv : ∀ x < 256, (x ^^^ v0) ^^^ v0 = x := fun x _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [← finSum_involution 256 (fun x => x ^^^ v0) hlt hinv]
    apply finSum_congr; intro a _
    rw [← finSum_involution 256 (fun x => x ^^^ v0) hlt hinv]
    apply finSum_congr; intro b _
    rw [← finSum_involution 256 (fun x => x ^^^ v0) hlt hinv]
    apply finSum_congr; intro c _
    rw [← finSum_involution 256 (fun x => x ^^^ v0) hlt hinv]
    apply finSum_congr; intro d _
    have hx : ∀ x y, wEntry isRed (x ^^^ v0) (y ^^^ v0) = wEntry isRed x y := fun x y => by
      unfold wEntry; dsimp only
      have : (x ^^^ v0) ^^^ (y ^^^ v0) = x ^^^ y := by
        apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
        cases x.testBit j <;> cases y.testBit j <;> cases v0.testBit j <;> rfl
      rw [this]
    have hx0 : ∀ y, wEntry isRed v0 (y ^^^ v0) = wEntry isRed 0 y := fun y => by
      have := hx 0 y; simpa using this
    unfold prod10; simp only [hx0, hx]
  rw [finSum_congr hshift, finSum_const]

/-- Certificate check for a linear involution `g` on GF(2)^8 preserving both `PIN_H` and `PIN_F`. -/
def checkLinInv (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) : Bool :=
  let g := applyCols c0 c1 c2 c3 c4 c5 c6 c7
  checkPow2 (fun x => (g x < 256) && (g (g x) == x) && (hBit (g x) == hBit x) && (fBit (g x) == fBit x)) 8 0

theorem linInv_wEntry (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (hc : checkLinInv c0 c1 c2 c3 c4 c5 c6 c7 = true) (isRed : Bool) :
    let g := applyCols c0 c1 c2 c3 c4 c5 c6 c7
    (∀ x < 256, g x < 256) ∧ (∀ x < 256, g (g x) = x) ∧
    (∀ x < 256, ∀ y < 256, wEntry isRed (g x) (g y) = wEntry isRed x y) := by
  intro g
  have hall := check256_true _ hc
  have hlt : ∀ x < 256, g x < 256 := fun x hx => by
    have h := hall x hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
  have hinv : ∀ x < 256, g (g x) = x := fun x hx => by
    have h := hall x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2
  have hh : ∀ x < 256, hBit (g x) = hBit x := fun x hx => by
    have h := hall x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
  have hf : ∀ x < 256, fBit (g x) = fBit x := fun x hx => by
    have h := hall x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  refine ⟨hlt, hinv, fun x hx y hy => ?_⟩
  unfold wEntry; dsimp only
  have hxy_lt : x ^^^ y < 256 := Nat.xor_lt_two_pow (n := 8) hx hy
  have hgx : g x ^^^ g y = g (x ^^^ y) := (applyCols_xor c0 c1 c2 c3 c4 c5 c6 c7 x y).symm
  rw [hgx, hh _ hxy_lt, hf _ hxy_lt]

theorem linInv_innerPair (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (hc : checkLinInv c0 c1 c2 c3 c4 c5 c6 c7 = true) (isRed : Bool) (a b : Nat) (ha : a < 256) (hb : b < 256) :
    let g := applyCols c0 c1 c2 c3 c4 c5 c6 c7
    innerPair isRed (g a) (g b) = innerPair isRed a b := by
  intro g
  have ⟨hlt, hinv, hw⟩ := linInv_wEntry c0 c1 c2 c3 c4 c5 c6 c7 hc isRed
  have hg0 : g 0 = 0 := by unfold g applyCols; simp [bitAt_zero]
  unfold innerPair
  rw [← finSum_involution 256 g hlt hinv]
  apply finSum_congr; intro c hc_lt
  rw [← finSum_involution 256 g hlt hinv]
  apply finSum_congr; intro d hd_lt
  unfold prod10
  have hw0 : ∀ y < 256, wEntry isRed 0 (g y) = wEntry isRed 0 y := fun y hy => by
    have h := hw 0 (by omega) y hy
    dsimp only [g] at hg0
    rw [hg0] at h
    exact h
  rw [hw0 a ha, hw0 b hb, hw0 c hc_lt, hw0 d hd_lt,
      hw a ha b hb, hw a ha c hc_lt, hw a ha d hd_lt,
      hw b hb c hc_lt, hw b hb d hd_lt, hw c hc_lt d hd_lt]

theorem linInv_pairSumA (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (hc : checkLinInv c0 c1 c2 c3 c4 c5 c6 c7 = true) (isRed : Bool) (a : Nat) (ha : a < 256) :
    let g := applyCols c0 c1 c2 c3 c4 c5 c6 c7
    pairSumA isRed (g a) = pairSumA isRed a := by
  intro g
  have ⟨hlt, hinv, _⟩ := linInv_wEntry c0 c1 c2 c3 c4 c5 c6 c7 hc isRed
  unfold pairSumA
  rw [← finSum_involution 256 g hlt hinv]
  apply finSum_congr; intro b hb
  exact linInv_innerPair c0 c1 c2 c3 c4 c5 c6 c7 hc isRed a b ha hb

theorem linInv_innerPair_stab (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (hc : checkLinInv c0 c1 c2 c3 c4 c5 c6 c7 = true) (isRed : Bool) (a : Nat) (ha : a < 256)
    (hfix : applyCols c0 c1 c2 c3 c4 c5 c6 c7 a = a) (b : Nat) (hb : b < 256) :
    innerPair isRed a (applyCols c0 c1 c2 c3 c4 c5 c6 c7 b) = innerPair isRed a b := by
  have h := linInv_innerPair c0 c1 c2 c3 c4 c5 c6 c7 hc isRed a b ha hb
  dsimp only at h; rw [hfix] at h; exact h

/-- Pure-data 8-column representation of a linear involution on GF(2)^8. -/
structure LinCols where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat

def LinCols.apply (m : LinCols) (x : Nat) : Nat :=
  applyCols m.c0 m.c1 m.c2 m.c3 m.c4 m.c5 m.c6 m.c7 x

def defaultCols : LinCols := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

private theorem map_getD_eq_listGetD (gs : List LinCols) (i : Nat) (hi : i < gs.length) :
    (gs.map LinCols.apply).getD i id = (listGetD gs i defaultCols).apply := by
  induction gs generalizing i with
  | nil => simp at hi
  | cons g gs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

def natContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else natContains x ys

private theorem natContains_true_iff (x : Nat) : ∀ l, natContains x l = true ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [natContains]
  | cons y ys ih =>
    unfold natContains
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [beq_false_of_ne hxy, ih, hxy]

def checkNodup : List Nat → Bool
  | [] => true
  | x :: xs => !natContains x xs && checkNodup xs

private theorem checkNodup_true : ∀ l, checkNodup l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; decide
  | cons x xs ih =>
    intro h
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    have hc := (natContains_true_iff x xs).mpr hm
    rw [h.1] at hc; cases hc

def bDep (v : Nat) : Nat := v &&& 255
def bGid (v : Nat) : Nat := (v >>> 8) &&& 255
def bPar (v : Nat) : Nat := (v >>> 16) &&& 255
def bRep (v : Nat) : Nat := v >>> 24

private theorem mod_two_pow_of_succ (base k : Nat) (hb : base % 2 ^ (k + 1) = 0) :
    base % 2 ^ k = 0 ∧ (base + 2 ^ k) % 2 ^ k = 0 := by
  have hb0 : base % 2 ^ k = 0 := by
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hq : base = 2 ^ (k + 1) * (base / 2 ^ (k + 1)) := by
      have := Nat.div_add_mod base (2 ^ (k + 1)); omega
    rw [hq, h2, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  exact ⟨hb0, by rw [Nat.add_mod, hb0]; simp⟩

private theorem tree_get_node_left {α : Type} (l ri : Tree256 α) (k base i : Nat)
    (hb : base % 2 ^ (k + 1) = 0) (hi : i < 2 ^ k) :
    (Tree256.node l ri).get (k + 1) (base + i) = l.get k (base + i) := by
  have hq : base = 2 ^ (k + 1) * (base / 2 ^ (k + 1)) := by
    have := Nat.div_add_mod base (2 ^ (k + 1)); omega
  let q := base / 2 ^ (k + 1)
  have hbq : base = (2 * q) * 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    calc base = 2 ^ (k + 1) * q := hq
      _ = 2 ^ k * 2 * q := by rw [h2]
      _ = (2 * q) * 2 ^ k := by ac_rfl
  have hdiv : (base + i) / 2 ^ k = 2 * q := by
    rw [hbq, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hi, Nat.zero_add]
  have hbit : ((base + i) >>> k) &&& 1 = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hdiv]; omega
  simp [Tree256.get, hbit]

private theorem tree_get_node_right {α : Type} (l ri : Tree256 α) (k base i : Nat)
    (hb : base % 2 ^ (k + 1) = 0) (hi : i < 2 ^ k) :
    (Tree256.node l ri).get (k + 1) (base + (2 ^ k + i)) = ri.get k (base + 2 ^ k + i) := by
  have hq : base = 2 ^ (k + 1) * (base / 2 ^ (k + 1)) := by
    have := Nat.div_add_mod base (2 ^ (k + 1)); omega
  let q := base / 2 ^ (k + 1)
  have hbq : base + (2 ^ k + i) = i + (2 * q + 1) * 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    calc base + (2 ^ k + i) = 2 ^ (k + 1) * q + (2 ^ k + i) := by rw [← hq]
      _ = 2 ^ k * 2 * q + (2 ^ k + i) := by rw [h2]
      _ = i + (2 * q * 2 ^ k + 2 ^ k) := by ac_rfl
      _ = i + (2 * q + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
  have hdiv : (base + (2 ^ k + i)) / 2 ^ k = 2 * q + 1 := by
    rw [hbq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hi, Nat.zero_add]
  have hbit : ((base + (2 ^ k + i)) >>> k) &&& 1 = 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hdiv]; omega
  simp [Tree256.get, hbit, Nat.add_assoc]

def checkTree256 (P : Nat → Nat → Bool) : Nat → Nat → Tree256 Nat → Bool
  | 0, base, .leaf v => P base v
  | 0, base, .node l _ => P base (l.get 0 0)
  | k + 1, base, .leaf v => checkPow2 (fun x => P x v) (k + 1) base
  | k + 1, base, .node l ri =>
    checkTree256 P k base l && checkTree256 P k (base + (1 <<< k)) ri

private theorem checkTree256_true (P : Nat → Nat → Bool) :
    ∀ k base (t : Tree256 Nat), base % 2 ^ k = 0 →
      checkTree256 P k base t = true → ∀ i < 2 ^ k, P (base + i) (t.get k (base + i)) = true := by
  intro k
  induction k with
  | zero =>
    intro base t _ h i hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases t with
    | leaf v => simpa [checkTree256, Tree256.get] using h
    | node l ri => simpa [checkTree256, Tree256.get] using h
  | succ k ih =>
    intro base t hb h i hi
    cases t with
    | leaf v =>
      simp only [checkTree256] at h
      simp only [Tree256.get]
      exact checkPow2_true (fun x => P x v) (k + 1) base h i hi
    | node l ri =>
      simp only [checkTree256, Bool.and_eq_true] at h
      have hhalf : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have ⟨hb0, hb1⟩ := mod_two_pow_of_succ base k hb
      by_cases hlt : i < 2 ^ k
      · rw [tree_get_node_left l ri k base i hb hlt]
        exact ih base l hb0 h.1 i hlt
      · have hsub : i - 2 ^ k < 2 ^ k := by omega
        have hi_eq : i = 2 ^ k + (i - 2 ^ k) := by omega
        rw [hi_eq, tree_get_node_right l ri k base (i - 2 ^ k) hb hsub, ← Nat.add_assoc]
        rw [hhalf] at h
        exact ih (base + 2 ^ k) ri hb1 h.2 (i - 2 ^ k) hsub

def treeCountRep (r : Nat) : Nat → Tree256 Nat → Nat
  | 0, .leaf v => if bRep v == r then 1 else 0
  | 0, .node l _ => if bRep (l.get 0 0) == r then 1 else 0
  | k + 1, .leaf v => if bRep v == r then 2 ^ (k + 1) else 0
  | k + 1, .node l ri => treeCountRep r k l + treeCountRep r k ri

private theorem treeCountRep_eq_finSum (r : Nat) :
    ∀ k (t : Tree256 Nat) (base : Nat), base % 2 ^ k = 0 →
      treeCountRep r k t = finSum (2 ^ k) (fun i => if bRep (t.get k (base + i)) == r then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro t base _
    cases t with
    | leaf v => simp [treeCountRep, Tree256.get, finSum]
    | node l ri => simp [treeCountRep, Tree256.get, finSum]
  | succ k ih =>
    intro t base hb
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    cases t with
    | leaf v =>
      change (if bRep v == r then 2 ^ (k + 1) else 0) =
        finSum (2 ^ (k + 1)) (fun _ => if bRep v == r then 1 else 0)
      rw [finSum_const]
      cases (bRep v == r) <;> simp
    | node l ri =>
      simp only [treeCountRep]
      rw [hpow, finSum_split_add]
      have ⟨hb0, hb1⟩ := mod_two_pow_of_succ base k hb
      rw [ih l base hb0, ih ri (base + 2 ^ k) hb1]
      congr 1
      · apply finSum_congr; intro i hi
        rw [tree_get_node_left l ri k base i hb hi]
      · apply finSum_congr; intro i hi
        rw [tree_get_node_right l ri k base i hb hi]

/-- Structural single-tree BFS parent-edge verifier (zero `tget` for `x`, 1 `tget` for `par`). -/
def checkBFSDep (gs : List LinCols) (bfsT : Tree256 Nat) (reps : List Nat) : Bool :=
  let glen := gs.length
  checkTree256 (fun x v =>
    let d := bDep v
    let r := bRep v
    natContains r reps &&
    if d == 0 then r == x
    else
      let p := bPar v
      let g := bGid v
      let pv := tget bfsT p
      Nat.blt p 256 && Nat.blt (bDep pv) d && (bRep pv == r) && Nat.blt g glen &&
      ((listGetD gs g defaultCols).apply p == x)) 8 0 bfsT

/-- Direct tree-walk multiplicity verifier (zero `tget` calls). -/
def checkBFSMult (bfsT : Tree256 Nat) (orbs : List (Nat × Nat)) : Bool :=
  orbs.all (fun (r, m) => m == treeCountRep r 8 bfsT)

theorem bfs_forest_from_checks (f : Nat → Nat) (gs : List LinCols)
    (hinv : ∀ g ∈ gs, ∀ x < 256, f (g.apply x) = f x)
    (bfsT : Tree256 Nat) (orbs : List (Nat × Nat))
    (hnodup : checkNodup (orbs.map Prod.fst) = true)
    (hdep : checkBFSDep gs bfsT (orbs.map Prod.fst) = true)
    (hmult : checkBFSMult bfsT orbs = true) :
    finSum 256 f = orbs.foldl (fun acc p => acc + p.2 * f p.1) 0 := by
  have hall := checkTree256_true _ 8 0 bfsT (by simp) hdep
  have hinv' : ∀ g ∈ gs.map LinCols.apply, ∀ x < 256, f (g x) = f x := by
    intro g hg x hx
    have ⟨m, hm, hmeq⟩ := List.mem_map.mp hg
    rw [← hmeq]; exact hinv m hm x hx
  apply bfs_forest_sum f (gs.map LinCols.apply) hinv'
    (fun x => bRep (tget bfsT x)) (fun x => bPar (tget bfsT x))
    (fun x => bGid (tget bfsT x)) (fun x => bDep (tget bfsT x)) orbs
  · intro x hx
    have h := hall x hx
    simp only [Nat.zero_add] at h
    change (natContains (bRep (tget bfsT x)) (orbs.map Prod.fst) &&
      if (bDep (tget bfsT x) == 0) = true then (bRep (tget bfsT x) == x)
      else
        let p := bPar (tget bfsT x)
        let g := bGid (tget bfsT x)
        let pv := tget bfsT p
        Nat.blt p 256 && Nat.blt (bDep pv) (bDep (tget bfsT x)) &&
        (bRep pv == bRep (tget bfsT x)) && Nat.blt g gs.length &&
        ((listGetD gs g defaultCols).apply p == x)) = true at h
    simp only [Bool.and_eq_true] at h
    have hbranch := h.2
    constructor
    · intro hd0
      simp only [hd0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hbranch
      exact hbranch
    · intro hdpos
      have hne : (bDep (tget bfsT x) == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hbranch
      have ⟨⟨⟨⟨hp_lt, hp_dep⟩, hp_rep⟩, hgid_lt⟩, hgx⟩ := hbranch
      refine ⟨hp_lt, hp_dep, hp_rep, ?_, ?_⟩
      · rw [List.length_map]; exact hgid_lt
      · rw [map_getD_eq_listGetD gs (bGid (tget bfsT x)) hgid_lt]; exact hgx
  · intro x hx
    have h := hall x hx
    simp only [Nat.zero_add, Bool.and_eq_true] at h
    exact (natContains_true_iff _ _).mp h.1
  · exact checkNodup_true _ hnodup
  · intro p hp
    have hm := List.all_eq_true.mp hmult p hp
    rw [beq_iff_eq] at hm
    have hcnt := treeCountRep_eq_finSum p.1 8 bfsT 0 (by simp)
    simp only [Nat.zero_add] at hcnt
    rw [hm, hcnt]; rfl

private theorem foldl_congr_fn (f g : Nat → Nat) (l : List (Nat × Nat))
    (h : ∀ p ∈ l, f p.1 = g p.1) :
    l.foldl (fun acc p => acc + p.2 * f p.1) 0 =
    l.foldl (fun acc p => acc + p.2 * g p.1) 0 := by
  have hgen : ∀ (xs : List (Nat × Nat)) (acc : Nat),
      (∀ p ∈ xs, f p.1 = g p.1) →
      xs.foldl (fun acc p => acc + p.2 * f p.1) acc =
      xs.foldl (fun acc p => acc + p.2 * g p.1) acc := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons p xs ih =>
      intro acc hp
      simp only [List.foldl_cons]
      rw [hp p (List.mem_cons_self ..)]
      exact ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  exact hgen l 0 h

private theorem foldl_innerPair_eq_evalPairMask (isRed : Bool) (a : Nat) (ha : a < 256)
    (l : List (Nat × Nat)) (hlt : l.all (fun p => decide (p.1 < 256)) = true) :
    l.foldl (fun acc p => acc + p.2 * innerPair isRed a p.1) 0 =
    l.foldl (fun acc p => acc + p.2 * evalPairMask isRed a p.1) 0 :=
  foldl_congr_fn (innerPair isRed a) (evalPairMask isRed a) l (fun p hp =>
    (evalPairMask_eq isRed a p.1 ha (of_decide_eq_true (List.all_eq_true.mp hlt p hp))).symm)

-- Deduplicated Linear Involution Generators (17 unique across Stage 1 & Stage 2)
def genU_0 : LinCols := ⟨2, 1, 4, 16, 8, 32, 64, 128⟩
private theorem genU_ok_0 : checkLinInv 2 1 4 16 8 32 64 128 = true := rfl
def genU_1 : LinCols := ⟨10, 2, 34, 3, 61, 6, 64, 128⟩
private theorem genU_ok_1 : checkLinInv 10 2 34 3 61 6 64 128 = true := rfl
def genU_2 : LinCols := ⟨8, 2, 4, 1, 16, 32, 64, 128⟩
private theorem genU_ok_2 : checkLinInv 8 2 4 1 16 32 64 128 = true := rfl
def genU_3 : LinCols := ⟨1, 2, 4, 79, 87, 103, 64, 199⟩
private theorem genU_ok_3 : checkLinInv 1 2 4 79 87 103 64 199 = true := rfl
def genU_4 : LinCols := ⟨1, 2, 4, 8, 16, 32, 192, 128⟩
private theorem genU_ok_4 : checkLinInv 1 2 4 8 16 32 192 128 = true := rfl
def genU_5 : LinCols := ⟨5, 6, 4, 12, 20, 59, 64, 128⟩
private theorem genU_ok_5 : checkLinInv 5 6 4 12 20 59 64 128 = true := rfl
def genU_6 : LinCols := ⟨1, 3, 5, 62, 17, 33, 64, 128⟩
private theorem genU_ok_6 : checkLinInv 1 3 5 62 17 33 64 128 = true := rfl
def genU_7 : LinCols := ⟨1, 4, 2, 8, 32, 16, 64, 128⟩
private theorem genU_ok_7 : checkLinInv 1 4 2 8 32 16 64 128 = true := rfl
def genU_8 : LinCols := ⟨1, 16, 4, 8, 2, 32, 64, 128⟩
private theorem genU_ok_8 : checkLinInv 1 16 4 8 2 32 64 128 = true := rfl
def genU_9 : LinCols := ⟨24, 47, 48, 17, 16, 20, 64, 128⟩
private theorem genU_ok_9 : checkLinInv 24 47 48 17 16 20 64 128 = true := rfl
def genU_10 : LinCols := ⟨93, 94, 4, 8, 16, 124, 64, 220⟩
private theorem genU_ok_10 : checkLinInv 93 94 4 8 16 124 64 220 = true := rfl
def genU_11 : LinCols := ⟨154, 153, 4, 147, 139, 32, 219, 128⟩
private theorem genU_ok_11 : checkLinInv 154 153 4 147 139 32 219 128 = true := rfl
def genU_12 : LinCols := ⟨90, 89, 4, 83, 75, 32, 64, 155⟩
private theorem genU_ok_12 : checkLinInv 90 89 4 83 75 32 64 155 = true := rfl
def genU_13 : LinCols := ⟨3, 2, 6, 10, 61, 34, 64, 128⟩
private theorem genU_ok_13 : checkLinInv 3 2 6 10 61 34 64 128 = true := rfl
def genU_14 : LinCols := ⟨1, 87, 4, 93, 16, 117, 64, 213⟩
private theorem genU_ok_14 : checkLinInv 1 87 4 93 16 117 64 213 = true := rfl
def genU_15 : LinCols := ⟨20, 47, 17, 48, 16, 24, 64, 128⟩
private theorem genU_ok_15 : checkLinInv 20 47 17 48 16 24 64 128 = true := rfl
def genU_16 : LinCols := ⟨6, 2, 3, 34, 61, 10, 64, 128⟩
private theorem genU_ok_16 : checkLinInv 6 2 3 34 61 10 64 128 = true := rfl

-- Stage 1 Involution Orbit Data (6 generators -> 8 orbits)
def stage1Cols : List LinCols := [genU_0, genU_1, genU_2, genU_3, genU_4, genU_5]
def stage1Orbs : List (Nat × Nat) := [(0, 1), (1, 96), (7, 16), (9, 24), (11, 96), (27, 3), (64, 16), (137, 4)]
def s1BfsTree : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 16842753) (.leaf 17433090))) (.node (.node (.leaf 19005701) (.leaf 16844033)) (.node (.leaf 16909570) (.leaf 117899264)))) (.node (.node (.node (.leaf 16843265) (.leaf 151584768)) (.node (.leaf 16843009) (.leaf 185270272))) (.node (.node (.leaf 17302786) (.leaf 189399813)) (.node (.leaf 117899777) (.leaf 185271553))))) (.node (.node (.node (.node (.leaf 17301506) (.leaf 17432578)) (.node (.leaf 151584769) (.leaf 185270273))) (.node (.node (.leaf 17827075) (.leaf 118358018)) (.node (.leaf 186450181) (.leaf 185795842)))) (.node (.node (.node (.leaf 17891843) (.leaf 186253315)) (.node (.leaf 185795074) (.leaf 454754304))) (.node (.node (.leaf 118817283) (.leaf 186189060)) (.node (.leaf 186254595) (.leaf 18088196)))))) (.node (.node (.node (.node (.node (.leaf 17170691) (.leaf 17563907)) (.node (.leaf 20776196) (.leaf 120193538))) (.node (.node (.leaf 155124995) (.leaf 187564292)) (.node (.leaf 190907139) (.leaf 187564548)))) (.node (.node (.node (.leaf 17105154) (.leaf 185532674)) (.node (.leaf 117899521) (.leaf 187958533))) (.node (.node (.leaf 186974725) (.leaf 456523778)) (.node (.leaf 188022787) (.leaf 20381700))))) (.node (.node (.node (.node (.leaf 19398659) (.leaf 120193026)) (.node (.leaf 187236355) (.leaf 187434246))) (.node (.node (.leaf 186188036) (.leaf 185794818)) (.node (.leaf 454754561) (.leaf 17891587)))) (.node (.node (.node (.leaf 120652291) (.leaf 187041028)) (.node (.leaf 186975493) (.leaf 18875652))) (.node (.node (.leaf 188023299) (.leaf 17826051)) (.node (.leaf 20382212) (.leaf 152174850))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 189072643)) (.node (.leaf 189138180) (.leaf 189268227))) (.node (.node (.leaf 190972164) (.leaf 189530626)) (.node (.leaf 189071363) (.leaf 156107266)))) (.node (.node (.node (.leaf 189531394) (.leaf 118358786)) (.node (.leaf 188809476) (.leaf 21955843))) (.node (.node (.leaf 185271041) (.leaf 17433346)) (.node (.leaf 151585537) (.leaf 17302274))))) (.node (.node (.node (.node (.leaf 190055683) (.leaf 192348421)) (.node (.leaf 118817539) (.leaf 22480132))) (.node (.node (.leaf 185795330) (.leaf 152175362)) (.node (.leaf 17892099) (.leaf 17826563)))) (.node (.node (.node (.leaf 192807172) (.leaf 22873349)) (.node (.leaf 22938885) (.leaf 1088095239))) (.node (.node (.leaf 156566019) (.leaf 22413572)) (.node (.leaf 22479364) (.leaf 190054659)))))) (.node (.node (.node (.node (.node (.leaf 189137156) (.leaf 189530370)) (.node (.leaf 190906371) (.leaf 156107010))) (.node (.node (.leaf 119735043) (.leaf 24773893)) (.node (.leaf 18940676) (.leaf 18875140)))) (.node (.node (.node (.leaf 190906883) (.leaf 21954819)) (.node (.leaf 157483523) (.leaf 21823747))) (.node (.node (.leaf 23527685) (.leaf 1089274885)) (.node (.leaf 23527941) (.leaf 191890693))))) (.node (.node (.node (.node (.leaf 191365124) (.leaf 158859780)) (.node (.leaf 23658500) (.leaf 23789572))) (.node (.node (.leaf 23790852) (.leaf 22216965)) (.node (.leaf 1089864710) (.leaf 191366404)))) (.node (.node (.node (.leaf 155124483) (.leaf 20841221)) (.node (.leaf 20775684) (.leaf 188482308))) (.node (.node (.leaf 23528709) (.leaf 189792516)) (.node (.leaf 190907651) (.leaf 121111300)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 164037380) (.leaf 197526277)) (.node (.leaf 197460740) (.leaf 197395206))) (.node (.node (.leaf 197329669) (.leaf 193004806)) (.node (.leaf 193070341) (.leaf 1086325506)))) (.node (.node (.node (.leaf 193004038) (.leaf 2307457024)) (.node (.leaf 193003782) (.leaf 26411016))) (.node (.node (.leaf 193463559) (.leaf 27984136)) (.node (.leaf 1082589699) (.leaf 27853064))))) (.node (.node (.node (.node (.leaf 193462279) (.leaf 194511366)) (.node (.leaf 2307457025) (.leaf 26870279))) (.node (.node (.leaf 194969863) (.leaf 1083047940)) (.node (.leaf 27066632) (.leaf 26412296)))) (.node (.node (.node (.leaf 199164677) (.leaf 31326982)) (.node (.leaf 31261446) (.leaf 165413637))) (.node (.node (.leaf 1083507205) (.leaf 26805511)) (.node (.leaf 26871047) (.leaf 198705926)))))) (.node (.node (.node (.node (.node (.leaf 193331462) (.leaf 197002503)) (.node (.leaf 193200390) (.leaf 1084883460))) (.node (.node (.leaf 2310997251) (.leaf 28049926)) (.node (.leaf 27590663) (.leaf 28049670)))) (.node (.node (.node (.leaf 196543751) (.leaf 32375559)) (.node (.leaf 1082589443) (.leaf 32244487))) (.node (.node (.leaf 32178949) (.leaf 166331141)) (.node (.leaf 32047877) (.leaf 199754501))))) (.node (.node (.node (.node (.leaf 196019462) (.leaf 1084882948)) (.node (.leaf 32834311) (.leaf 28050694))) (.node (.node (.leaf 32703238) (.leaf 32637702)) (.node (.leaf 166789894) (.leaf 200278790)))) (.node (.node (.node (.leaf 1085342213) (.leaf 27657480)) (.node (.leaf 27591943) (.leaf 196083975))) (.node (.node (.leaf 26870023) (.leaf 197001223)) (.node (.leaf 194511110) (.leaf 2308047106))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077937153) (.leaf 197461252)) (.node (.leaf 197526789) (.leaf 197656836))) (.node (.node (.leaf 189006853) (.leaf 189072387)) (.node (.leaf 189137924) (.leaf 155649027)))) (.node (.node (.node (.leaf 197920003) (.leaf 122225667)) (.node (.leaf 197198085) (.leaf 30344452))) (.node (.node (.leaf 189531138) (.leaf 21824515)) (.node (.leaf 156107778) (.leaf 21955587))))) (.node (.node (.node (.node (.leaf 198444292) (.leaf 200737030)) (.node (.leaf 122815492) (.leaf 30868741))) (.node (.node (.leaf 190055427) (.leaf 156566531)) (.node (.leaf 22414340) (.leaf 22479876)))) (.node (.node (.node (.leaf 201195781) (.leaf 31261958)) (.node (.leaf 31327494) (.leaf 1089863942))) (.node (.node (.leaf 157025284) (.leaf 22873093)) (.node (.leaf 22938629) (.leaf 190776324)))))) (.node (.node (.node (.node (.node (.leaf 190841861) (.leaf 190907395)) (.node (.leaf 190972932) (.leaf 157484035))) (.node (.node (.leaf 123995140) (.leaf 33162502)) (.node (.leaf 23462917) (.leaf 23528453)))) (.node (.node (.node (.leaf 191366148) (.leaf 23659524)) (.node (.leaf 157942788) (.leaf 23790596))) (.node (.node (.leaf 23856134) (.leaf 1084883716)) (.node (.leaf 23987206) (.leaf 200279302))))) (.node (.node (.node (.node (.leaf 191890437) (.leaf 158401541)) (.node (.leaf 24249349) (.leaf 24314885))) (.node (.node (.leaf 32179461) (.leaf 30605574)) (.node (.leaf 1085342469) (.leaf 199755013)))) (.node (.node (.node (.leaf 158860292) (.leaf 24708102)) (.node (.leaf 24773637) (.leaf 192611333))) (.node (.node (.leaf 31917318) (.leaf 198181125)) (.node (.leaf 199296260) (.leaf 125764613)))))))))
private theorem s1NodupOk : checkNodup (stage1Orbs.map Prod.fst) = true := rfl
private theorem s1DepOk : checkBFSDep stage1Cols s1BfsTree (stage1Orbs.map Prod.fst) = true := rfl
private theorem s1MultOk : checkBFSMult s1BfsTree stage1Orbs = true := rfl

theorem stage1_reduction (isRed : Bool) :
    finSum 256 (pairSumA isRed) = stage1Orbs.foldl (fun acc p => acc + p.2 * pairSumA isRed p.1) 0 := by
  have hi0 : ∀ x < 256, pairSumA isRed (genU_0.apply x) = pairSumA isRed x := fun x hx => linInv_pairSumA 2 1 4 16 8 32 64 128 genU_ok_0 isRed x hx
  have hi1 : ∀ x < 256, pairSumA isRed (genU_1.apply x) = pairSumA isRed x := fun x hx => linInv_pairSumA 10 2 34 3 61 6 64 128 genU_ok_1 isRed x hx
  have hi2 : ∀ x < 256, pairSumA isRed (genU_2.apply x) = pairSumA isRed x := fun x hx => linInv_pairSumA 8 2 4 1 16 32 64 128 genU_ok_2 isRed x hx
  have hi3 : ∀ x < 256, pairSumA isRed (genU_3.apply x) = pairSumA isRed x := fun x hx => linInv_pairSumA 1 2 4 79 87 103 64 199 genU_ok_3 isRed x hx
  have hi4 : ∀ x < 256, pairSumA isRed (genU_4.apply x) = pairSumA isRed x := fun x hx => linInv_pairSumA 1 2 4 8 16 32 192 128 genU_ok_4 isRed x hx
  have hi5 : ∀ x < 256, pairSumA isRed (genU_5.apply x) = pairSumA isRed x := fun x hx => linInv_pairSumA 5 6 4 12 20 59 64 128 genU_ok_5 isRed x hx
  have hinv : ∀ g ∈ stage1Cols, ∀ x < 256, pairSumA isRed (g.apply x) = pairSumA isRed x := by
    intro g hg
    simp only [stage1Cols, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
    · exact hi5
  exact bfs_forest_from_checks (pairSumA isRed) stage1Cols hinv s1BfsTree stage1Orbs s1NodupOk s1DepOk s1MultOk

-- Stage 2 Stabilizer Orbit Data (8 reps -> 125 pairs)
def s2Cols_0 : List LinCols := [genU_0, genU_1, genU_2, genU_3, genU_4, genU_5]
def s2Orbs_0 : List (Nat × Nat) := [(0, 1), (1, 96), (7, 16), (9, 24), (11, 96), (27, 3), (64, 16), (137, 4)]
def s2Bfs_0 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 16842753) (.leaf 17433090))) (.node (.node (.leaf 19005701) (.leaf 16844033)) (.node (.leaf 16909570) (.leaf 117899264)))) (.node (.node (.node (.leaf 16843265) (.leaf 151584768)) (.node (.leaf 16843009) (.leaf 185270272))) (.node (.node (.leaf 17302786) (.leaf 189399813)) (.node (.leaf 117899777) (.leaf 185271553))))) (.node (.node (.node (.node (.leaf 17301506) (.leaf 17432578)) (.node (.leaf 151584769) (.leaf 185270273))) (.node (.node (.leaf 17827075) (.leaf 118358018)) (.node (.leaf 186450181) (.leaf 185795842)))) (.node (.node (.node (.leaf 17891843) (.leaf 186253315)) (.node (.leaf 185795074) (.leaf 454754304))) (.node (.node (.leaf 118817283) (.leaf 186189060)) (.node (.leaf 186254595) (.leaf 18088196)))))) (.node (.node (.node (.node (.node (.leaf 17170691) (.leaf 17563907)) (.node (.leaf 20776196) (.leaf 120193538))) (.node (.node (.leaf 155124995) (.leaf 187564292)) (.node (.leaf 190907139) (.leaf 187564548)))) (.node (.node (.node (.leaf 17105154) (.leaf 185532674)) (.node (.leaf 117899521) (.leaf 187958533))) (.node (.node (.leaf 186974725) (.leaf 456523778)) (.node (.leaf 188022787) (.leaf 20381700))))) (.node (.node (.node (.node (.leaf 19398659) (.leaf 120193026)) (.node (.leaf 187236355) (.leaf 187434246))) (.node (.node (.leaf 186188036) (.leaf 185794818)) (.node (.leaf 454754561) (.leaf 17891587)))) (.node (.node (.node (.leaf 120652291) (.leaf 187041028)) (.node (.leaf 186975493) (.leaf 18875652))) (.node (.node (.leaf 188023299) (.leaf 17826051)) (.node (.leaf 20382212) (.leaf 152174850))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 189072643)) (.node (.leaf 189138180) (.leaf 189268227))) (.node (.node (.leaf 190972164) (.leaf 189530626)) (.node (.leaf 189071363) (.leaf 156107266)))) (.node (.node (.node (.leaf 189531394) (.leaf 118358786)) (.node (.leaf 188809476) (.leaf 21955843))) (.node (.node (.leaf 185271041) (.leaf 17433346)) (.node (.leaf 151585537) (.leaf 17302274))))) (.node (.node (.node (.node (.leaf 190055683) (.leaf 192348421)) (.node (.leaf 118817539) (.leaf 22480132))) (.node (.node (.leaf 185795330) (.leaf 152175362)) (.node (.leaf 17892099) (.leaf 17826563)))) (.node (.node (.node (.leaf 192807172) (.leaf 22873349)) (.node (.leaf 22938885) (.leaf 1088095239))) (.node (.node (.leaf 156566019) (.leaf 22413572)) (.node (.leaf 22479364) (.leaf 190054659)))))) (.node (.node (.node (.node (.node (.leaf 189137156) (.leaf 189530370)) (.node (.leaf 190906371) (.leaf 156107010))) (.node (.node (.leaf 119735043) (.leaf 24773893)) (.node (.leaf 18940676) (.leaf 18875140)))) (.node (.node (.node (.leaf 190906883) (.leaf 21954819)) (.node (.leaf 157483523) (.leaf 21823747))) (.node (.node (.leaf 23527685) (.leaf 1089274885)) (.node (.leaf 23527941) (.leaf 191890693))))) (.node (.node (.node (.node (.leaf 191365124) (.leaf 158859780)) (.node (.leaf 23658500) (.leaf 23789572))) (.node (.node (.leaf 23790852) (.leaf 22216965)) (.node (.leaf 1089864710) (.leaf 191366404)))) (.node (.node (.node (.leaf 155124483) (.leaf 20841221)) (.node (.leaf 20775684) (.leaf 188482308))) (.node (.node (.leaf 23528709) (.leaf 189792516)) (.node (.leaf 190907651) (.leaf 121111300)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 164037380) (.leaf 197526277)) (.node (.leaf 197460740) (.leaf 197395206))) (.node (.node (.leaf 197329669) (.leaf 193004806)) (.node (.leaf 193070341) (.leaf 1086325506)))) (.node (.node (.node (.leaf 193004038) (.leaf 2307457024)) (.node (.leaf 193003782) (.leaf 26411016))) (.node (.node (.leaf 193463559) (.leaf 27984136)) (.node (.leaf 1082589699) (.leaf 27853064))))) (.node (.node (.node (.node (.leaf 193462279) (.leaf 194511366)) (.node (.leaf 2307457025) (.leaf 26870279))) (.node (.node (.leaf 194969863) (.leaf 1083047940)) (.node (.leaf 27066632) (.leaf 26412296)))) (.node (.node (.node (.leaf 199164677) (.leaf 31326982)) (.node (.leaf 31261446) (.leaf 165413637))) (.node (.node (.leaf 1083507205) (.leaf 26805511)) (.node (.leaf 26871047) (.leaf 198705926)))))) (.node (.node (.node (.node (.node (.leaf 193331462) (.leaf 197002503)) (.node (.leaf 193200390) (.leaf 1084883460))) (.node (.node (.leaf 2310997251) (.leaf 28049926)) (.node (.leaf 27590663) (.leaf 28049670)))) (.node (.node (.node (.leaf 196543751) (.leaf 32375559)) (.node (.leaf 1082589443) (.leaf 32244487))) (.node (.node (.leaf 32178949) (.leaf 166331141)) (.node (.leaf 32047877) (.leaf 199754501))))) (.node (.node (.node (.node (.leaf 196019462) (.leaf 1084882948)) (.node (.leaf 32834311) (.leaf 28050694))) (.node (.node (.leaf 32703238) (.leaf 32637702)) (.node (.leaf 166789894) (.leaf 200278790)))) (.node (.node (.node (.leaf 1085342213) (.leaf 27657480)) (.node (.leaf 27591943) (.leaf 196083975))) (.node (.node (.leaf 26870023) (.leaf 197001223)) (.node (.leaf 194511110) (.leaf 2308047106))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077937153) (.leaf 197461252)) (.node (.leaf 197526789) (.leaf 197656836))) (.node (.node (.leaf 189006853) (.leaf 189072387)) (.node (.leaf 189137924) (.leaf 155649027)))) (.node (.node (.node (.leaf 197920003) (.leaf 122225667)) (.node (.leaf 197198085) (.leaf 30344452))) (.node (.node (.leaf 189531138) (.leaf 21824515)) (.node (.leaf 156107778) (.leaf 21955587))))) (.node (.node (.node (.node (.leaf 198444292) (.leaf 200737030)) (.node (.leaf 122815492) (.leaf 30868741))) (.node (.node (.leaf 190055427) (.leaf 156566531)) (.node (.leaf 22414340) (.leaf 22479876)))) (.node (.node (.node (.leaf 201195781) (.leaf 31261958)) (.node (.leaf 31327494) (.leaf 1089863942))) (.node (.node (.leaf 157025284) (.leaf 22873093)) (.node (.leaf 22938629) (.leaf 190776324)))))) (.node (.node (.node (.node (.node (.leaf 190841861) (.leaf 190907395)) (.node (.leaf 190972932) (.leaf 157484035))) (.node (.node (.leaf 123995140) (.leaf 33162502)) (.node (.leaf 23462917) (.leaf 23528453)))) (.node (.node (.node (.leaf 191366148) (.leaf 23659524)) (.node (.leaf 157942788) (.leaf 23790596))) (.node (.node (.leaf 23856134) (.leaf 1084883716)) (.node (.leaf 23987206) (.leaf 200279302))))) (.node (.node (.node (.node (.leaf 191890437) (.leaf 158401541)) (.node (.leaf 24249349) (.leaf 24314885))) (.node (.node (.leaf 32179461) (.leaf 30605574)) (.node (.leaf 1085342469) (.leaf 199755013)))) (.node (.node (.node (.leaf 158860292) (.leaf 24708102)) (.node (.leaf 24773637) (.leaf 192611333))) (.node (.node (.leaf 31917318) (.leaf 198181125)) (.node (.leaf 199296260) (.leaf 125764613)))))))))
private theorem s2NodupOk_0 : checkNodup (s2Orbs_0.map Prod.fst) = true := rfl
private theorem s2DepOk_0 : checkBFSDep s2Cols_0 s2Bfs_0 (s2Orbs_0.map Prod.fst) = true := rfl
private theorem s2MultOk_0 : checkBFSMult s2Bfs_0 s2Orbs_0 = true := rfl
private theorem s2LtOk_0 : s2Orbs_0.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_0 (isRed : Bool) :
    pairSumA isRed 0 = s2Orbs_0.foldl (fun acc p => acc + p.2 * innerPair isRed 0 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 0 (genU_0.apply b) = innerPair isRed 0 b := fun b hb => linInv_innerPair_stab 2 1 4 16 8 32 64 128 genU_ok_0 isRed 0 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 0 (genU_1.apply b) = innerPair isRed 0 b := fun b hb => linInv_innerPair_stab 10 2 34 3 61 6 64 128 genU_ok_1 isRed 0 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 0 (genU_2.apply b) = innerPair isRed 0 b := fun b hb => linInv_innerPair_stab 8 2 4 1 16 32 64 128 genU_ok_2 isRed 0 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 0 (genU_3.apply b) = innerPair isRed 0 b := fun b hb => linInv_innerPair_stab 1 2 4 79 87 103 64 199 genU_ok_3 isRed 0 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 0 (genU_4.apply b) = innerPair isRed 0 b := fun b hb => linInv_innerPair_stab 1 2 4 8 16 32 192 128 genU_ok_4 isRed 0 (by omega) rfl b hb
  have hi5 : ∀ b < 256, innerPair isRed 0 (genU_5.apply b) = innerPair isRed 0 b := fun b hb => linInv_innerPair_stab 5 6 4 12 20 59 64 128 genU_ok_5 isRed 0 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_0, ∀ b < 256, innerPair isRed 0 (g.apply b) = innerPair isRed 0 b := by
    intro g hg
    simp only [s2Cols_0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
    · exact hi5
  exact bfs_forest_from_checks (innerPair isRed 0) s2Cols_0 hinv s2Bfs_0 s2Orbs_0 s2NodupOk_0 s2DepOk_0 s2MultOk_0

def s2Cols_1 : List LinCols := [genU_6, genU_7, genU_8, genU_3, genU_4]
def s2Orbs_1 : List (Nat × Nat) := [(0, 1), (1, 1), (2, 32), (6, 8), (7, 8), (8, 12), (9, 12), (10, 32), (11, 32), (14, 8), (15, 8), (18, 12), (19, 12), (22, 32), (26, 2), (27, 2), (54, 1), (55, 1), (64, 8), (65, 8), (90, 8), (91, 8), (136, 2), (137, 2), (146, 2), (147, 2)]
def s2Bfs_1 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 33685504) (.leaf 33685505))) (.node (.node (.leaf 33685761) (.leaf 33751298)) (.node (.leaf 101056512) (.leaf 117899264)))) (.node (.node (.node (.leaf 134742016) (.leaf 151584768)) (.node (.leaf 168427520) (.leaf 185270272))) (.node (.node (.leaf 168427777) (.leaf 185270529)) (.node (.leaf 235798528) (.leaf 252641280))))) (.node (.node (.node (.node (.leaf 33686017) (.leaf 33751554)) (.node (.leaf 303169536) (.leaf 320012288))) (.node (.node (.leaf 101057025) (.leaf 117899777)) (.node (.leaf 370540544) (.leaf 370540545)))) (.node (.node (.node (.leaf 168428033) (.leaf 185270785)) (.node (.leaf 437911552) (.leaf 454754304))) (.node (.node (.leaf 235799041) (.leaf 252641793)) (.node (.leaf 187564291) (.leaf 170852611)))))) (.node (.node (.node (.node (.node (.leaf 34603266) (.leaf 34668803)) (.node (.leaf 101974274) (.leaf 118817026))) (.node (.node (.leaf 303169793) (.leaf 320012545)) (.node (.leaf 370540801) (.leaf 370606338)))) (.node (.node (.node (.leaf 169345282) (.leaf 186188034)) (.node (.leaf 238551554) (.leaf 255394306))) (.node (.node (.leaf 437911553) (.leaf 454754305)) (.node (.leaf 188482050) (.leaf 171770370))))) (.node (.node (.node (.node (.leaf 102892035) (.leaf 119734787)) (.node (.leaf 372506883) (.leaf 372572420))) (.node (.node (.leaf 371589634) (.leaf 371655171)) (.node (.leaf 909508608) (.leaf 926351360)))) (.node (.node (.node (.leaf 235798529) (.leaf 252641281)) (.node (.leaf 188481794) (.leaf 171770114))) (.node (.node (.leaf 185270273) (.leaf 168427521)) (.node (.leaf 134742017) (.leaf 151584769))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 1094778880)) (.node (.leaf 374342147) (.leaf 374407682))) (.node (.node (.leaf 373424388) (.leaf 373489923)) (.node (.leaf 324272642) (.leaf 307560962)))) (.node (.node (.node (.leaf 252642049) (.leaf 235799297)) (.node (.leaf 185402114) (.leaf 168559362))) (.node (.node (.leaf 185271041) (.leaf 168428289)) (.node (.leaf 151585537) (.leaf 134742785))))) (.node (.node (.node (.node (.leaf 370606850) (.leaf 370541313)) (.node (.leaf 118817538) (.leaf 101974786))) (.node (.node (.leaf 320013057) (.leaf 303170305)) (.node (.leaf 34669315) (.leaf 34603778)))) (.node (.node (.node (.leaf 189399555) (.leaf 172687875)) (.node (.leaf 1515847680) (.leaf 1532690432))) (.node (.node (.leaf 156107266) (.leaf 139395586)) (.node (.leaf 174981381) (.leaf 191824133)))))) (.node (.node (.node (.node (.node (.leaf 371655427) (.leaf 371589890)) (.node (.leaf 321192706) (.leaf 304349954))) (.node (.node (.leaf 119735043) (.leaf 102892291)) (.node (.leaf 35717892) (.leaf 35652355)))) (.node (.node (.node (.leaf 190316804) (.leaf 173605124)) (.node (.leaf 158859779) (.leaf 142148099))) (.node (.node (.leaf 1515847681) (.leaf 1532690433)) (.node (.leaf 175899140) (.leaf 192741892))))) (.node (.node (.node (.node (.leaf 325190147) (.leaf 308478467)) (.node (.leaf 41156870) (.leaf 41222405))) (.node (.node (.leaf 40239621) (.leaf 40305156)) (.node (.leaf 1089864711) (.leaf 1106707463)))) (.node (.node (.node (.leaf 155124482) (.leaf 138281730)) (.node (.leaf 171770626) (.leaf 188482306))) (.node (.node (.leaf 171639555) (.leaf 188351235)) (.node (.leaf 255394562) (.leaf 238551810)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 315032324) (.leaf 331744004)) (.node (.leaf 382010117) (.leaf 381944582))) (.node (.node (.leaf 381879044) (.leaf 381813509)) (.node (.leaf 1103168258) (.leaf 1086325506)))) (.node (.node (.node (.leaf 2290614272) (.leaf 2307457024)) (.node (.leaf 194511368) (.leaf 177799688))) (.node (.node (.leaf 193593609) (.leaf 176881929)) (.node (.leaf 1536950787) (.leaf 1520239107))))) (.node (.node (.node (.node (.leaf 377618950) (.leaf 377684487)) (.node (.leaf 2459041792) (.leaf 2475884544))) (.node (.node (.leaf 1099301379) (.leaf 1082589699)) (.node (.leaf 44433673) (.leaf 44499210)))) (.node (.node (.node (.leaf 199164679) (.leaf 182321927)) (.node (.leaf 148701956) (.leaf 165413636))) (.node (.node (.leaf 1541079810) (.leaf 1524237058)) (.node (.leaf 181994245) (.leaf 198705925)))))) (.node (.node (.node (.node (.node (.leaf 378536199) (.leaf 378601736)) (.node (.leaf 1100218628) (.leaf 1083506948))) (.node (.node (.leaf 2459042049) (.leaf 2475884801)) (.node (.leaf 45351432) (.leaf 45416969)))) (.node (.node (.node (.leaf 200213254) (.leaf 183370502)) (.node (.leaf 1542259459) (.leaf 1525416707))) (.node (.node (.leaf 149619461) (.leaf 166331141)) (.node (.leaf 183042822) (.leaf 199754502))))) (.node (.node (.node (.node (.leaf 1101136389) (.leaf 1084424709)) (.node (.leaf 49611526) (.leaf 49545991))) (.node (.node (.leaf 49480455) (.leaf 49414920)) (.node (.leaf 317784837) (.leaf 334496517)))) (.node (.node (.node (.leaf 1537868292) (.leaf 1521156612)) (.node (.leaf 180093192) (.leaf 196935944))) (.node (.node (.leaf 179175943) (.leaf 196018695)) (.node (.leaf 2290614273) (.leaf 2307457025))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077937153) (.leaf 1094779905)) (.node (.leaf 373425156) (.leaf 373490691))) (.node (.node (.leaf 373556229) (.leaf 373621764)) (.node (.leaf 323355651) (.leaf 306643971)))) (.node (.node (.node (.leaf 256377858) (.leaf 239666178)) (.node (.leaf 189400067) (.leaf 172688387))) (.node (.node (.leaf 189531138) (.leaf 172819458)) (.node (.leaf 156107778) (.leaf 139396098))))) (.node (.node (.node (.node (.leaf 374342659) (.leaf 374408194)) (.node (.leaf 122815491) (.leaf 106103811))) (.node (.node (.leaf 324273154) (.leaf 307561474)) (.node (.leaf 39191556) (.leaf 39257091)))) (.node (.node (.node (.leaf 190317572) (.leaf 173605892)) (.node (.leaf 1515848705) (.leaf 1532691457))) (.node (.node (.leaf 157025283) (.leaf 140313603)) (.node (.leaf 173933574) (.leaf 190776326)))))) (.node (.node (.node (.node (.node (.leaf 375391236) (.leaf 375456771)) (.node (.leaf 325190659) (.leaf 308478979))) (.node (.node (.leaf 123995140) (.leaf 107283460)) (.node (.leaf 40240133) (.leaf 40305668)))) (.node (.node (.node (.leaf 191366149) (.leaf 174654469)) (.node (.leaf 157942788) (.leaf 141231108))) (.node (.node (.leaf 1517028354) (.leaf 1533871106)) (.node (.leaf 174982149) (.leaf 191824901))))) (.node (.node (.node (.node (.leaf 326108164) (.leaf 309396484)) (.node (.leaf 41026567) (.leaf 41092102))) (.node (.node (.leaf 41157638) (.leaf 41223173)) (.node (.leaf 1085342470) (.leaf 1102054150)))) (.node (.node (.node (.leaf 158860291) (.leaf 142148611)) (.node (.leaf 175768579) (.leaf 192611331))) (.node (.node (.leaf 175899652) (.leaf 192742404)) (.node (.leaf 259916803) (.leaf 243205123)))))))))
private theorem s2NodupOk_1 : checkNodup (s2Orbs_1.map Prod.fst) = true := rfl
private theorem s2DepOk_1 : checkBFSDep s2Cols_1 s2Bfs_1 (s2Orbs_1.map Prod.fst) = true := rfl
private theorem s2MultOk_1 : checkBFSMult s2Bfs_1 s2Orbs_1 = true := rfl
private theorem s2LtOk_1 : s2Orbs_1.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_1 (isRed : Bool) :
    pairSumA isRed 1 = s2Orbs_1.foldl (fun acc p => acc + p.2 * innerPair isRed 1 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 1 (genU_6.apply b) = innerPair isRed 1 b := fun b hb => linInv_innerPair_stab 1 3 5 62 17 33 64 128 genU_ok_6 isRed 1 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 1 (genU_7.apply b) = innerPair isRed 1 b := fun b hb => linInv_innerPair_stab 1 4 2 8 32 16 64 128 genU_ok_7 isRed 1 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 1 (genU_8.apply b) = innerPair isRed 1 b := fun b hb => linInv_innerPair_stab 1 16 4 8 2 32 64 128 genU_ok_8 isRed 1 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 1 (genU_3.apply b) = innerPair isRed 1 b := fun b hb => linInv_innerPair_stab 1 2 4 79 87 103 64 199 genU_ok_3 isRed 1 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 1 (genU_4.apply b) = innerPair isRed 1 b := fun b hb => linInv_innerPair_stab 1 2 4 8 16 32 192 128 genU_ok_4 isRed 1 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_1, ∀ b < 256, innerPair isRed 1 (g.apply b) = innerPair isRed 1 b := by
    intro g hg
    simp only [s2Cols_1, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  exact bfs_forest_from_checks (innerPair isRed 1) s2Cols_1 hinv s2Bfs_1 s2Orbs_1 s2NodupOk_1 s2DepOk_1 s2MultOk_1

def s2Cols_2 : List LinCols := [genU_0, genU_9, genU_10, genU_4, genU_5]
def s2Orbs_2 : List (Nat × Nat) := [(0, 1), (1, 48), (7, 1), (8, 48), (9, 12), (11, 48), (14, 12), (25, 48), (27, 3), (28, 3), (64, 12), (71, 12), (137, 4), (142, 4)]
def s2Bfs_2 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 16842753) (.leaf 20381956))) (.node (.node (.leaf 19923204) (.leaf 16843777)) (.node (.leaf 16909314) (.leaf 117899264)))) (.node (.node (.node (.leaf 134742016) (.leaf 151584768)) (.node (.leaf 135331842) (.leaf 185270272))) (.node (.node (.leaf 134743041) (.leaf 188285187)) (.node (.leaf 235798528) (.leaf 185271297))))) (.node (.node (.node (.node (.leaf 134742017) (.leaf 134742273)) (.node (.leaf 151584769) (.leaf 185270273))) (.node (.node (.leaf 135267330) (.leaf 235798529)) (.node (.leaf 185532674) (.leaf 185795586)))) (.node (.node (.node (.leaf 16843009) (.leaf 421068800)) (.node (.leaf 421068801) (.leaf 454754304))) (.node (.node (.leaf 471597056) (.leaf 421069825)) (.node (.leaf 421135362) (.leaf 17170691)))))) (.node (.node (.node (.node (.node (.leaf 135528707) (.leaf 135004418)) (.node (.leaf 136380419) (.leaf 238552067))) (.node (.node (.leaf 155124739) (.leaf 187039746)) (.node (.leaf 185270529) (.leaf 185794818)))) (.node (.node (.node (.leaf 17105154) (.leaf 421331202)) (.node (.leaf 472973314) (.leaf 422839300))) (.node (.node (.leaf 422904068) (.leaf 456523778)) (.node (.leaf 421134594) (.leaf 16908546))))) (.node (.node (.node (.node (.leaf 19858435) (.leaf 471597313)) (.node (.leaf 422117379) (.leaf 422315013))) (.node (.node (.leaf 426246659) (.leaf 422445059)) (.node (.leaf 454754561) (.leaf 19857411)))) (.node (.node (.node (.leaf 236257538) (.leaf 187040770)) (.node (.leaf 186975235) (.leaf 136315908))) (.node (.node (.leaf 187106307) (.leaf 138280964)) (.node (.leaf 134873347) (.leaf 152174850))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 423953410)) (.node (.leaf 424018947) (.leaf 427229444))) (.node (.node (.leaf 426770692) (.leaf 421069313)) (.node (.leaf 421134850) (.leaf 1195835392)))) (.node (.node (.node (.leaf 189858053) (.leaf 236257794)) (.node (.leaf 185991683) (.leaf 139396101))) (.node (.node (.leaf 190906630) (.leaf 135332354)) (.node (.leaf 152175106) (.leaf 139854084))))) (.node (.node (.node (.node (.leaf 190055430) (.leaf 185401860)) (.node (.leaf 235799041) (.leaf 140968198))) (.node (.node (.leaf 190841093) (.leaf 151585281)) (.node (.leaf 134873603) (.leaf 139395077)))) (.node (.node (.node (.leaf 423690499) (.leaf 22873090)) (.node (.leaf 22938627) (.leaf 1088094983))) (.node (.node (.leaf 1205601031) (.leaf 16843265)) (.node (.leaf 16908802) (.leaf 424018179)))))) (.node (.node (.node (.node (.node (.leaf 192611332) (.leaf 190971909)) (.node (.leaf 192610564) (.leaf 155124227))) (.node (.node (.leaf 238551555) (.leaf 142344453)) (.node (.leaf 142148612) (.leaf 142345221)))) (.node (.node (.node (.leaf 423952642) (.leaf 22872322)) (.node (.leaf 1206518533) (.leaf 20382212))) (.node (.node (.leaf 24314884) (.leaf 1089274629)) (.node (.leaf 22675716) (.leaf 423756036))))) (.node (.node (.node (.node (.leaf 426246147) (.leaf 1206977286)) (.node (.leaf 23658499) (.leaf 19857923))) (.node (.node (.leaf 19399171) (.leaf 23855365)) (.node (.leaf 1089864454) (.leaf 426247171)))) (.node (.node (.node (.leaf 156565762) (.leaf 139264259)) (.node (.leaf 142147588) (.leaf 187105795))) (.node (.node (.leaf 136315396) (.leaf 190972933)) (.node (.leaf 189399300) (.leaf 240255234)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1205600775) (.leaf 429392135)) (.node (.leaf 430899464) (.leaf 434045445))) (.node (.node (.leaf 433586693) (.leaf 430440712)) (.node (.leaf 429850887) (.leaf 1088094727)))) (.node (.node (.node (.leaf 198443527) (.leaf 2307457024)) (.node (.leaf 197001479) (.leaf 148308487))) (.node (.node (.leaf 195100936) (.leaf 146342152)) (.node (.leaf 2391670784) (.leaf 148046344))))) (.node (.node (.node (.node (.leaf 197919240) (.leaf 193593352)) (.node (.leaf 2307457025) (.leaf 147784198))) (.node (.node (.leaf 197657095) (.leaf 2391670785)) (.node (.leaf 143458313) (.leaf 143852551)))) (.node (.node (.node (.leaf 432275974) (.leaf 26869767)) (.node (.leaf 28180742) (.leaf 1204224514))) (.node (.node (.leaf 1086325250) (.leaf 27853064)) (.node (.leaf 26870791) (.leaf 432210438)))))) (.node (.node (.node (.node (.node (.leaf 194248968) (.leaf 197002247)) (.node (.leaf 201196038) (.leaf 2394424323))) (.node (.node (.leaf 2310996995) (.leaf 150536709)) (.node (.leaf 150602246) (.leaf 143851783)))) (.node (.node (.node (.leaf 431424519) (.leaf 32834055)) (.node (.leaf 1085341700) (.leaf 28442887))) (.node (.node (.leaf 28639493) (.leaf 1203109892)) (.node (.leaf 32637445) (.leaf 431423495))))) (.node (.node (.node (.node (.leaf 428081414) (.leaf 1083965699)) (.node (.leaf 32375302) (.leaf 28050438))) (.node (.node (.leaf 28049414) (.leaf 32047620)) (.node (.leaf 1201340675) (.leaf 428015878)))) (.node (.node (.node (.leaf 2392129794) (.leaf 149225991)) (.node (.leaf 145032198) (.leaf 195166471))) (.node (.node (.leaf 145031430) (.leaf 199295495)) (.node (.leaf 199361030) (.leaf 2308047106))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936897) (.leaf 432342019)) (.node (.leaf 432407556) (.leaf 435618053))) (.node (.node (.leaf 423887621) (.leaf 423953154)) (.node (.leaf 424018691) (.leaf 1195836161)))) (.node (.node (.node (.leaf 189268742) (.leaf 239665923)) (.node (.leaf 189399812) (.leaf 147784710))) (.node (.node (.leaf 189530887) (.leaf 139264771)) (.node (.leaf 156107523) (.leaf 139395845))))) (.node (.node (.node (.node (.leaf 198444039) (.leaf 189858565)) (.node (.leaf 240255746) (.leaf 149356807))) (.node (.node (.leaf 199229702) (.leaf 156566274)) (.node (.leaf 139854596) (.leaf 139920134)))) (.node (.node (.node (.leaf 432079108) (.leaf 31261699)) (.node (.leaf 31327236) (.leaf 1089863942))) (.node (.node (.leaf 1206976774) (.leaf 22872834)) (.node (.leaf 22938371) (.leaf 425657092)))))) (.node (.node (.node (.node (.node (.leaf 200999941) (.leaf 190907142)) (.node (.leaf 190972677) (.leaf 157483780))) (.node (.node (.leaf 241435396) (.leaf 140837638)) (.node (.leaf 150537221) (.leaf 150733830)))) (.node (.node (.node (.leaf 426246915) (.leaf 23659267)) (.node (.leaf 1203110404) (.leaf 23790341))) (.node (.node (.leaf 32703493) (.leaf 1085342212)) (.node (.leaf 31064325) (.leaf 432144645))))) (.node (.node (.node (.node (.leaf 426771204) (.leaf 1202520581)) (.node (.leaf 24249092) (.leaf 24314628))) (.node (.node (.leaf 24380164) (.leaf 32243974)) (.node (.leaf 1084883461) (.leaf 434635780)))) (.node (.node (.node (.leaf 158860035) (.leaf 142148356)) (.node (.leaf 142213893) (.leaf 192611076))) (.node (.node (.leaf 142344965) (.leaf 199361542)) (.node (.leaf 192807685) (.leaf 243204867)))))))))
private theorem s2NodupOk_2 : checkNodup (s2Orbs_2.map Prod.fst) = true := rfl
private theorem s2DepOk_2 : checkBFSDep s2Cols_2 s2Bfs_2 (s2Orbs_2.map Prod.fst) = true := rfl
private theorem s2MultOk_2 : checkBFSMult s2Bfs_2 s2Orbs_2 = true := rfl
private theorem s2LtOk_2 : s2Orbs_2.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_2 (isRed : Bool) :
    pairSumA isRed 7 = s2Orbs_2.foldl (fun acc p => acc + p.2 * innerPair isRed 7 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 7 (genU_0.apply b) = innerPair isRed 7 b := fun b hb => linInv_innerPair_stab 2 1 4 16 8 32 64 128 genU_ok_0 isRed 7 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 7 (genU_9.apply b) = innerPair isRed 7 b := fun b hb => linInv_innerPair_stab 24 47 48 17 16 20 64 128 genU_ok_9 isRed 7 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 7 (genU_10.apply b) = innerPair isRed 7 b := fun b hb => linInv_innerPair_stab 93 94 4 8 16 124 64 220 genU_ok_10 isRed 7 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 7 (genU_4.apply b) = innerPair isRed 7 b := fun b hb => linInv_innerPair_stab 1 2 4 8 16 32 192 128 genU_ok_4 isRed 7 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 7 (genU_5.apply b) = innerPair isRed 7 b := fun b hb => linInv_innerPair_stab 5 6 4 12 20 59 64 128 genU_ok_5 isRed 7 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_2, ∀ b < 256, innerPair isRed 7 (g.apply b) = innerPair isRed 7 b := by
    intro g hg
    simp only [s2Cols_2, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  exact bfs_forest_from_checks (innerPair isRed 7) s2Cols_2 hinv s2Bfs_2 s2Orbs_2 s2NodupOk_2 s2DepOk_2 s2MultOk_2

def s2Cols_3 : List LinCols := [genU_5, genU_1, genU_8, genU_11, genU_12]
def s2Orbs_3 : List (Nat × Nat) := [(0, 1), (1, 48), (2, 48), (7, 8), (9, 1), (11, 48), (18, 3), (19, 48), (27, 3), (64, 8), (71, 16), (73, 8), (128, 4), (135, 8), (137, 4)]
def s2Bfs_3 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 33685504) (.leaf 17891845))) (.node (.node (.leaf 35782916) (.leaf 16842753)) (.node (.leaf 33685505) (.leaf 117899264)))) (.node (.node (.node (.leaf 16974086) (.leaf 151584768)) (.node (.leaf 16843009) (.leaf 185270272))) (.node (.node (.leaf 18940165) (.leaf 187367684)) (.node (.leaf 119734532) (.leaf 185270273))))) (.node (.node (.node (.node (.leaf 33686017) (.leaf 20381956)) (.node (.leaf 303169536) (.leaf 320012288))) (.node (.node (.leaf 33948162) (.leaf 117899777)) (.node (.leaf 186450179) (.leaf 320012289)))) (.node (.node (.node (.leaf 17433090) (.leaf 185270785)) (.node (.leaf 322699524) (.leaf 454754304))) (.node (.node (.leaf 118358533) (.leaf 185532930)) (.node (.leaf 320471045) (.leaf 34865411)))))) (.node (.node (.node (.node (.node (.leaf 33947906) (.leaf 20840452)) (.node (.leaf 37552131) (.leaf 120652291))) (.node (.node (.leaf 306118658) (.leaf 321782019)) (.node (.leaf 187957763) (.leaf 322241026)))) (.node (.node (.node (.leaf 17105154) (.leaf 185532674)) (.node (.leaf 117899521) (.leaf 187957251))) (.node (.node (.leaf 321323267) (.leaf 456523778)) (.node (.leaf 322240514) (.leaf 37552643))))) (.node (.node (.node (.node (.leaf 37421316) (.leaf 120193026)) (.node (.leaf 187236355) (.leaf 321650692))) (.node (.node (.leaf 186188034) (.leaf 320012545)) (.node (.leaf 454754561) (.leaf 19398659)))) (.node (.node (.node (.leaf 120193538) (.leaf 187826436)) (.node (.leaf 329319172) (.leaf 35651587))) (.node (.node (.leaf 321782275) (.leaf 34603266)) (.node (.leaf 18350339) (.leaf 303169793))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 320472069)) (.node (.leaf 186188802) (.leaf 323485954))) (.node (.node (.leaf 190972164) (.leaf 320734214)) (.node (.leaf 186450947) (.leaf 1195835392)))) (.node (.node (.node (.leaf 320013313) (.leaf 1229520896)) (.node (.leaf 332464901) (.leaf 34604034))) (.node (.node (.leaf 320275458) (.leaf 40567044)) (.node (.leaf 1197670660) (.leaf 34866179))))) (.node (.node (.node (.node (.leaf 185271297) (.leaf 323158531)) (.node (.leaf 1237910275) (.leaf 24445189))) (.node (.node (.leaf 185533442) (.leaf 1195835905)) (.node (.leaf 39649539) (.leaf 17564678)))) (.node (.node (.node (.leaf 331547396) (.leaf 33686529)) (.node (.leaf 16843777) (.leaf 1086325507))) (.node (.node (.leaf 1204224771) (.leaf 33948674)) (.node (.leaf 17105922) (.leaf 190054659)))))) (.node (.node (.node (.node (.node (.leaf 189137156) (.leaf 323748099)) (.node (.leaf 192741379) (.leaf 1198588419))) (.node (.node (.leaf 1241449219) (.leaf 20841476)) (.node (.leaf 37553155) (.leaf 24903683)))) (.node (.node (.node (.leaf 322110469) (.leaf 38732036)) (.node (.leaf 1195835649) (.leaf 41156611))) (.node (.node (.leaf 20382724) (.leaf 1089864451)) (.node (.leaf 24904195) (.leaf 187958275))))) (.node (.node (.node (.node (.leaf 187368452) (.leaf 1198129154)) (.node (.leaf 40435717) (.leaf 19399683))) (.node (.node (.leaf 39387394) (.leaf 23527940)) (.node (.leaf 1089274628) (.leaf 321651716)))) (.node (.node (.node (.leaf 1198129666) (.leaf 35783684)) (.node (.leaf 18940933) (.leaf 190840837))) (.node (.node (.leaf 22675714) (.leaf 189792514)) (.node (.leaf 325124100) (.leaf 1239679748)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2155872256) (.leaf 320471813)) (.node (.leaf 186188546) (.leaf 327680258))) (.node (.node (.leaf 194970628) (.leaf 320733958)) (.node (.leaf 186450691) (.leaf 2273771520)))) (.node (.node (.node (.leaf 320013057) (.leaf 2307457024)) (.node (.leaf 328270852) (.leaf 34603778))) (.node (.node (.leaf 320275202) (.leaf 43385860)) (.node (.leaf 2274690050) (.leaf 34865923))))) (.node (.node (.node (.node (.leaf 185271041) (.leaf 327352835)) (.node (.leaf 2307458049) (.leaf 28639493))) (.node (.node (.leaf 185533186) (.leaf 2273772033)) (.node (.leaf 43843843) (.leaf 17564422)))) (.node (.node (.node (.leaf 327353347) (.leaf 33686273)) (.node (.leaf 16843521) (.leaf 2155873281))) (.node (.node (.leaf 2273772545) (.leaf 33948418)) (.node (.leaf 17105666) (.leaf 194248963)))))) (.node (.node (.node (.node (.node (.leaf 193331460) (.leaf 327942403)) (.node (.leaf 196935683) (.leaf 2276524547))) (.node (.node (.leaf 2310995971) (.leaf 20841220)) (.node (.leaf 37552899) (.leaf 29097987)))) (.node (.node (.node (.leaf 322110213) (.leaf 42926340)) (.node (.leaf 2273771777) (.leaf 45350915))) (.node (.node (.leaf 20382468) (.leaf 2159411203)) (.node (.leaf 29098499) (.leaf 187958019))))) (.node (.node (.node (.node (.leaf 187368196) (.leaf 2276065282)) (.node (.leaf 44630021) (.leaf 19399427))) (.node (.node (.leaf 43581698) (.leaf 27722244)) (.node (.leaf 2157641986) (.leaf 321651460)))) (.node (.node (.node (.leaf 2276065794) (.leaf 35783428)) (.node (.leaf 18940677) (.leaf 195035141))) (.node (.node (.leaf 26870018) (.leaf 193986818)) (.node (.leaf 329318404) (.leaf 2308047106))))))) (.node (.node (.node (.node (.node (.node (.leaf 1088095234) (.leaf 332005637)) (.node (.leaf 193070083) (.leaf 331874563))) (.node (.node (.leaf 190776068) (.leaf 331415558)) (.node (.leaf 193332228) (.leaf 1205601282)))) (.node (.node (.node (.leaf 327681026) (.leaf 1238500354)) (.node (.leaf 324076292) (.leaf 42664963))) (.node (.node (.leaf 327943171) (.leaf 39191300)) (.node (.leaf 1196753666) (.leaf 42927108))))) (.node (.node (.node (.node (.leaf 193987586) (.leaf 331547140)) (.node (.leaf 1229521665) (.leaf 32833797))) (.node (.node (.leaf 194249731) (.leaf 1204683779)) (.node (.leaf 48038148) (.leaf 30605318)))) (.node (.node (.node (.leaf 323158787) (.leaf 43582466)) (.node (.leaf 26870786) (.leaf 1077936897))) (.node (.node (.leaf 1195836161) (.leaf 43844611)) (.node (.leaf 27132931) (.leaf 198443268)))))) (.node (.node (.node (.node (.node (.leaf 197525765) (.leaf 329319428)) (.node (.leaf 195167236) (.leaf 1199047427))) (.node (.node (.leaf 1241448451) (.leaf 27591685)) (.node (.leaf 44434436) (.leaf 24904451)))) (.node (.node (.node (.leaf 329778182) (.leaf 47120645)) (.node (.leaf 1198588675) (.leaf 44762116))) (.node (.node (.leaf 31916292) (.leaf 1089863683)) (.node (.leaf 33292804) (.leaf 196019204))))) (.node (.node (.node (.node (.leaf 196084741) (.leaf 1198129922)) (.node (.leaf 40436485) (.leaf 28509188))) (.node (.node (.leaf 45351939) (.leaf 23986948)) (.node (.leaf 1088094466) (.leaf 330761221)))) (.node (.node (.node (.leaf 1197671172) (.leaf 45679621)) (.node (.leaf 28967942) (.leaf 190841605))) (.node (.node (.leaf 31064323) (.leaf 196936707)) (.node (.leaf 332923140) (.leaf 1238499586)))))))))
private theorem s2NodupOk_3 : checkNodup (s2Orbs_3.map Prod.fst) = true := rfl
private theorem s2DepOk_3 : checkBFSDep s2Cols_3 s2Bfs_3 (s2Orbs_3.map Prod.fst) = true := rfl
private theorem s2MultOk_3 : checkBFSMult s2Bfs_3 s2Orbs_3 = true := rfl
private theorem s2LtOk_3 : s2Orbs_3.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_3 (isRed : Bool) :
    pairSumA isRed 9 = s2Orbs_3.foldl (fun acc p => acc + p.2 * innerPair isRed 9 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 9 (genU_5.apply b) = innerPair isRed 9 b := fun b hb => linInv_innerPair_stab 5 6 4 12 20 59 64 128 genU_ok_5 isRed 9 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 9 (genU_1.apply b) = innerPair isRed 9 b := fun b hb => linInv_innerPair_stab 10 2 34 3 61 6 64 128 genU_ok_1 isRed 9 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 9 (genU_8.apply b) = innerPair isRed 9 b := fun b hb => linInv_innerPair_stab 1 16 4 8 2 32 64 128 genU_ok_8 isRed 9 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 9 (genU_11.apply b) = innerPair isRed 9 b := fun b hb => linInv_innerPair_stab 154 153 4 147 139 32 219 128 genU_ok_11 isRed 9 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 9 (genU_12.apply b) = innerPair isRed 9 b := fun b hb => linInv_innerPair_stab 90 89 4 83 75 32 64 155 genU_ok_12 isRed 9 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_3, ∀ b < 256, innerPair isRed 9 (g.apply b) = innerPair isRed 9 b := by
    intro g hg
    simp only [s2Cols_3, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  exact bfs_forest_from_checks (innerPair isRed 9) s2Cols_3 hinv s2Bfs_3 s2Orbs_3 s2NodupOk_3 s2DepOk_3 s2MultOk_3

def s2Cols_4 : List LinCols := [genU_13, genU_14, genU_2, genU_4, genU_15]
def s2Orbs_4 : List (Nat × Nat) := [(0, 1), (1, 32), (2, 12), (4, 32), (5, 8), (7, 8), (9, 12), (11, 1), (13, 32), (16, 2), (18, 12), (21, 8), (22, 32), (23, 8), (25, 12), (27, 2), (38, 1), (45, 1), (64, 8), (75, 8), (80, 8), (91, 8), (130, 2), (137, 2), (146, 2), (153, 2)]
def s2Bfs_4 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 33685504) (.leaf 16842753))) (.node (.node (.leaf 67371008) (.leaf 84213760)) (.node (.leaf 67371009) (.leaf 117899264)))) (.node (.node (.node (.leaf 16843265) (.leaf 151584768)) (.node (.leaf 16974338) (.leaf 185270272))) (.node (.node (.leaf 84214273) (.leaf 218955776)) (.node (.leaf 117899777) (.leaf 218955777))))) (.node (.node (.node (.node (.leaf 269484032) (.leaf 67372033)) (.node (.leaf 303169536) (.leaf 219808259))) (.node (.node (.leaf 16843777) (.leaf 353697792)) (.node (.leaf 370540544) (.leaf 387383296)))) (.node (.node (.node (.leaf 68223490) (.leaf 421068800)) (.node (.leaf 219087874) (.leaf 454754304))) (.node (.node (.leaf 353698305) (.leaf 371524612)) (.node (.leaf 387383809) (.leaf 17433603)))))) (.node (.node (.node (.node (.node (.leaf 68682755) (.leaf 84673538)) (.node (.leaf 70714372) (.leaf 120193538))) (.node (.node (.leaf 151585793) (.leaf 371982851)) (.node (.leaf 640024576) (.leaf 372113922)))) (.node (.node (.node (.leaf 86049283) (.leaf 222036995)) (.node (.leaf 117900289) (.leaf 219350020))) (.node (.node (.leaf 372835330) (.leaf 757923840)) (.node (.leaf 370541569) (.leaf 33686529))))) (.node (.node (.node (.node (.leaf 17302530) (.leaf 355992066)) (.node (.leaf 371655683) (.leaf 389677570))) (.node (.node (.leaf 421068801) (.leaf 218956801)) (.node (.leaf 454754305) (.leaf 71172611)))) (.node (.node (.node (.leaf 353697793) (.leaf 370540545)) (.node (.leaf 387383297) (.leaf 16974850))) (.node (.node (.leaf 221577730) (.leaf 269484033)) (.node (.leaf 67503106) (.leaf 303169537))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 373489666)) (.node (.leaf 387383553) (.leaf 370540801))) (.node (.node (.leaf 223413251) (.leaf 424411650)) (.node (.leaf 219349252) (.leaf 303169793)))) (.node (.node (.node (.leaf 373359107) (.leaf 354156802)) (.node (.leaf 373490178) (.leaf 1263206400))) (.node (.node (.leaf 421069057) (.leaf 68681987)) (.node (.leaf 306643458) (.leaf 73008132))))) (.node (.node (.node (.node (.leaf 1347420160) (.leaf 223871490)) (.node (.leaf 117899521) (.leaf 67502338))) (.node (.node (.leaf 373359619) (.leaf 157024770)) (.node (.leaf 16974082) (.leaf 33685761)))) (.node (.node (.node (.leaf 218956033) (.leaf 84672770)) (.node (.leaf 72548867) (.leaf 1532690432))) (.node (.node (.leaf 151585025) (.leaf 17301762)) (.node (.leaf 39256578) (.leaf 373949443)))))) (.node (.node (.node (.node (.node (.leaf 223872002) (.leaf 422838530)) (.node (.leaf 225903619) (.leaf 308937219))) (.node (.node (.leaf 355533059) (.leaf 22873091)) (.node (.leaf 1273365253) (.leaf 23986692)))) (.node (.node (.node (.leaf 425787907) (.leaf 75236356)) (.node (.leaf 306118914) (.leaf 72549379))) (.node (.node (.leaf 24708100) (.leaf 1089274629)) (.node (.leaf 22414339) (.leaf 389677314))))) (.node (.node (.node (.node (.leaf 371523844) (.leaf 157024258)) (.node (.leaf 22872067) (.leaf 41550339))) (.node (.node (.leaf 89718787) (.leaf 75235844)) (.node (.leaf 1532690433) (.leaf 223870978)))) (.node (.node (.node (.leaf 158401027) (.leaf 22413315)) (.node (.leaf 39256066) (.leaf 373490690))) (.node (.node (.leaf 72548355) (.leaf 1347420161)) (.node (.leaf 225903107) (.leaf 122814466)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 164954372) (.leaf 378799109)) (.node (.leaf 2189557760) (.leaf 381355014))) (.node (.node (.leaf 231801092) (.leaf 1355809026)) (.node (.leaf 226754565) (.leaf 1536033283)))) (.node (.node (.node (.leaf 377553414) (.leaf 2307457024)) (.node (.leaf 379520005) (.leaf 48103684))) (.node (.node (.leaf 1350894083) (.leaf 76480518)) (.node (.leaf 1541079298) (.leaf 81395973))))) (.node (.node (.node (.node (.leaf 432341252) (.leaf 226755589)) (.node (.leaf 2459041792) (.leaf 78316551))) (.node (.node (.leaf 381747460) (.leaf 1086324994)) (.node (.leaf 28181511) (.leaf 1268646403)))) (.node (.node (.node (.leaf 228590598) (.leaf 2576941056)) (.node (.leaf 76481542) (.leaf 315490564))) (.node (.node (.leaf 1083507203) (.leaf 27591687)) (.node (.leaf 1271595266) (.leaf 382337284)))))) (.node (.node (.node (.node (.node (.leaf 228720645) (.leaf 1353187844)) (.node (.leaf 234291460) (.leaf 1542848771))) (.node (.node (.leaf 2307458049) (.leaf 28049926)) (.node (.leaf 49479941) (.leaf 32637189)))) (.node (.node (.node (.leaf 1358758147) (.leaf 83624197)) (.node (.leaf 1537409540) (.leaf 78184454))) (.node (.node (.leaf 33095941) (.leaf 167248133)) (.node (.leaf 28049414) (.leaf 2189558785))))) (.node (.node (.node (.node (.leaf 379518981) (.leaf 1085800964)) (.node (.leaf 31916294) (.leaf 1268645891))) (.node (.node (.leaf 2576941057) (.leaf 79430151)) (.node (.leaf 316866821) (.leaf 228721669)))) (.node (.node (.node (.leaf 1083506691) (.leaf 28050438)) (.node (.leaf 1270022660) (.leaf 378798085))) (.node (.node (.leaf 78185478) (.leaf 434635013)) (.node (.leaf 230097414) (.leaf 2459041793))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936897) (.leaf 373359363)) (.node (.leaf 390202114) (.leaf 373490434))) (.node (.node (.leaf 231801860) (.leaf 423953155)) (.node (.leaf 222692101) (.leaf 306643714)))) (.node (.node (.node (.leaf 373818116) (.leaf 357106435)) (.node (.leaf 373949187) (.leaf 1263207169))) (.node (.node (.leaf 424411906) (.leaf 72155908)) (.node (.leaf 307102467) (.leaf 81396741))))) (.node (.node (.node (.node (.leaf 1347420929) (.leaf 223412995)) (.node (.leaf 122815234) (.leaf 72549123))) (.node (.node (.leaf 381748228) (.leaf 156566275)) (.node (.leaf 22414083) (.leaf 39256834)))) (.node (.node (.node (.leaf 223871746) (.leaf 89719555)) (.node (.leaf 73007876) (.leaf 1532691201))) (.node (.node (.leaf 157025026) (.leaf 22872835)) (.node (.leaf 39715587) (.leaf 382338052)))))) (.node (.node (.node (.node (.node (.leaf 232260611) (.leaf 425788163)) (.node (.leaf 234292228) (.leaf 308478724))) (.node (.node (.leaf 358875908) (.leaf 31261700)) (.node (.leaf 1270022404) (.leaf 32375301)))) (.node (.node (.node (.leaf 426246916) (.leaf 83624965)) (.node (.leaf 308937475) (.leaf 80937988))) (.node (.node (.leaf 33096709) (.leaf 1085800708)) (.node (.leaf 30802948) (.leaf 393151235))))) (.node (.node (.node (.node (.leaf 376439557) (.leaf 158401283)) (.node (.leaf 24249092) (.leaf 41091844))) (.node (.node (.leaf 91489028) (.leaf 74777349)) (.node (.leaf 1534460674) (.leaf 225903363)))) (.node (.node (.node (.leaf 158860036) (.leaf 24707844)) (.node (.leaf 41550595) (.leaf 381879299))) (.node (.node (.leaf 75236100) (.leaf 1350370050)) (.node (.leaf 226362116) (.leaf 125764355)))))))))
private theorem s2NodupOk_4 : checkNodup (s2Orbs_4.map Prod.fst) = true := rfl
private theorem s2DepOk_4 : checkBFSDep s2Cols_4 s2Bfs_4 (s2Orbs_4.map Prod.fst) = true := rfl
private theorem s2MultOk_4 : checkBFSMult s2Bfs_4 s2Orbs_4 = true := rfl
private theorem s2LtOk_4 : s2Orbs_4.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_4 (isRed : Bool) :
    pairSumA isRed 11 = s2Orbs_4.foldl (fun acc p => acc + p.2 * innerPair isRed 11 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 11 (genU_13.apply b) = innerPair isRed 11 b := fun b hb => linInv_innerPair_stab 3 2 6 10 61 34 64 128 genU_ok_13 isRed 11 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 11 (genU_14.apply b) = innerPair isRed 11 b := fun b hb => linInv_innerPair_stab 1 87 4 93 16 117 64 213 genU_ok_14 isRed 11 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 11 (genU_2.apply b) = innerPair isRed 11 b := fun b hb => linInv_innerPair_stab 8 2 4 1 16 32 64 128 genU_ok_2 isRed 11 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 11 (genU_4.apply b) = innerPair isRed 11 b := fun b hb => linInv_innerPair_stab 1 2 4 8 16 32 192 128 genU_ok_4 isRed 11 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 11 (genU_15.apply b) = innerPair isRed 11 b := fun b hb => linInv_innerPair_stab 20 47 17 48 16 24 64 128 genU_ok_15 isRed 11 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_4, ∀ b < 256, innerPair isRed 11 (g.apply b) = innerPair isRed 11 b := by
    intro g hg
    simp only [s2Cols_4, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  exact bfs_forest_from_checks (innerPair isRed 11) s2Cols_4 hinv s2Bfs_4 s2Orbs_4 s2NodupOk_4 s2DepOk_4 s2MultOk_4

def s2Cols_5 : List LinCols := [genU_0, genU_16, genU_2, genU_3, genU_4]
def s2Orbs_5 : List (Nat × Nat) := [(0, 1), (1, 64), (3, 32), (7, 16), (9, 24), (11, 64), (13, 32), (27, 1), (45, 2), (64, 16), (137, 4)]
def s2Bfs_5 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 16842753) (.leaf 50528256))) (.node (.node (.leaf 50528513) (.leaf 17170434)) (.node (.leaf 16843009) (.leaf 117899264)))) (.node (.node (.node (.leaf 16843265) (.leaf 151584768)) (.node (.leaf 50528769) (.leaf 185270272))) (.node (.node (.leaf 17105411) (.leaf 218955776)) (.node (.leaf 117899777) (.leaf 186974467))))) (.node (.node (.node (.node (.leaf 17301506) (.leaf 50987010)) (.node (.leaf 151584769) (.leaf 185270273))) (.node (.node (.leaf 17563652) (.leaf 118358018)) (.node (.leaf 218955777) (.leaf 188350724)))) (.node (.node (.node (.leaf 51446275) (.leaf 186253315)) (.node (.leaf 185795074) (.leaf 454754304))) (.node (.node (.leaf 118817283) (.leaf 186253571)) (.node (.leaf 186449924) (.leaf 51904772)))))) (.node (.node (.node (.node (.node (.leaf 50987266) (.leaf 19005443)) (.node (.leaf 17301762) (.leaf 118358274))) (.node (.node (.leaf 151585025) (.leaf 187039746)) (.node (.leaf 185270529) (.leaf 218956033)))) (.node (.node (.node (.leaf 18940420) (.leaf 221118723)) (.node (.leaf 119734787) (.leaf 187433220))) (.node (.node (.leaf 186974723) (.leaf 757923840)) (.node (.leaf 220660226) (.leaf 20381702))))) (.node (.node (.node (.node (.leaf 19398661) (.leaf 121111044)) (.node (.leaf 221577476) (.leaf 188350980))) (.node (.node (.leaf 187432964) (.leaf 222036483)) (.node (.leaf 757923841) (.leaf 20840965)))) (.node (.node (.node (.leaf 118817027) (.leaf 185794818)) (.node (.leaf 188284931) (.leaf 51446019))) (.node (.node (.leaf 219545858) (.leaf 17826051)) (.node (.leaf 20774916) (.leaf 152174850))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 189137156)) (.node (.leaf 188809221) (.leaf 222953986))) (.node (.node (.leaf 222494979) (.leaf 189530626)) (.node (.leaf 189071363) (.leaf 156107266)))) (.node (.node (.node (.leaf 185533188) (.leaf 118358786)) (.node (.leaf 218956545) (.leaf 17564420))) (.node (.node (.leaf 185271041) (.leaf 50987778)) (.node (.leaf 151585537) (.leaf 17302274))))) (.node (.node (.node (.node (.leaf 186057477) (.leaf 219546370)) (.node (.leaf 118817539) (.leaf 18088709))) (.node (.node (.leaf 185795330) (.leaf 152175362)) (.node (.leaf 51446531) (.leaf 17826563)))) (.node (.node (.node (.leaf 223412739) (.leaf 22675463)) (.node (.leaf 22217222) (.leaf 1088095239))) (.node (.node (.leaf 156566019) (.leaf 22937605)) (.node (.leaf 22479364) (.leaf 223871236)))))) (.node (.node (.node (.node (.node (.leaf 220660482) (.leaf 187040514)) (.node (.leaf 186974979) (.leaf 153355010))) (.node (.node (.leaf 119735043) (.leaf 19006211)) (.node (.leaf 18940676) (.leaf 52429571)))) (.node (.node (.node (.leaf 190906883) (.leaf 57540869)) (.node (.leaf 157483523) (.leaf 23855365))) (.node (.node (.leaf 23396868) (.leaf 1089274887)) (.node (.leaf 57082372) (.leaf 192348165))))) (.node (.node (.node (.node (.leaf 191365124) (.leaf 158859780)) (.node (.leaf 57999622) (.leaf 24773125))) (.node (.node (.leaf 23855109) (.leaf 58458629)) (.node (.leaf 1089864712) (.leaf 192807428)))) (.node (.node (.node (.leaf 155124483) (.leaf 20841221)) (.node (.leaf 20775684) (.leaf 222036739))) (.node (.node (.leaf 54199044) (.leaf 188351236)) (.node (.leaf 188285699) (.leaf 121111300)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 164037380) (.leaf 197526277)) (.node (.leaf 197460740) (.leaf 230949637))) (.node (.node (.leaf 230884100) (.leaf 197264135)) (.node (.leaf 197198598) (.leaf 1086325506)))) (.node (.node (.node (.leaf 193004038) (.leaf 2307457024)) (.node (.leaf 226689542) (.leaf 26411017))) (.node (.node (.leaf 193266184) (.leaf 61276425)) (.node (.leaf 1082589699) (.leaf 27590921))))) (.node (.node (.node (.node (.leaf 193462279) (.leaf 228065799)) (.node (.leaf 2307457025) (.leaf 26870280))) (.node (.node (.leaf 197001480) (.leaf 1083047940)) (.node (.leaf 62652682) (.leaf 28967177)))) (.node (.node (.node (.leaf 232719110) (.leaf 31326982)) (.node (.leaf 31261447) (.leaf 165413637))) (.node (.node (.leaf 1083507205) (.leaf 31064840)) (.node (.leaf 30999305) (.leaf 232260357)))))) (.node (.node (.node (.node (.node (.leaf 227148039) (.leaf 195559944)) (.node (.leaf 193462535) (.leaf 1083048196))) (.node (.node (.leaf 2307457281) (.leaf 28049928)) (.node (.leaf 27590665) (.leaf 61735432)))) (.node (.node (.node (.leaf 200213255) (.leaf 65929990)) (.node (.leaf 1084424709) (.leaf 32244486))) (.node (.node (.leaf 32178951) (.leaf 166331141)) (.node (.leaf 65602311) (.leaf 199754501))))) (.node (.node (.node (.node (.leaf 200737542) (.leaf 1085800966)) (.node (.leaf 66388743) (.leaf 32768775))) (.node (.node (.leaf 32703239) (.leaf 66192136)) (.node (.leaf 166789894) (.leaf 200278790)))) (.node (.node (.node (.leaf 1083506949) (.leaf 26411273)) (.node (.leaf 28508680) (.leaf 227606792))) (.node (.node (.leaf 62194185) (.leaf 197001224)) (.node (.leaf 196542983) (.leaf 2308047106))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077937153) (.leaf 188810245)) (.node (.leaf 188875782) (.leaf 222495747))) (.node (.node (.leaf 222561284) (.leaf 189072387)) (.node (.leaf 189137924) (.leaf 155649027)))) (.node (.node (.node (.leaf 189268997) (.leaf 122225667)) (.node (.leaf 222954498) (.leaf 21693445))) (.node (.node (.leaf 189531138) (.leaf 55378947)) (.node (.leaf 156107778) (.leaf 21955587))))) (.node (.node (.node (.node (.leaf 189793286) (.leaf 223413251)) (.node (.leaf 122815492) (.leaf 22217734))) (.node (.node (.leaf 190055427) (.leaf 156566531)) (.node (.leaf 55968772) (.leaf 22479876)))) (.node (.node (.node (.leaf 223872004) (.leaf 22610952)) (.node (.leaf 22676487) (.leaf 1083966214))) (.node (.node (.leaf 157025284) (.leaf 22873094)) (.node (.leaf 22938629) (.leaf 224330757)))))) (.node (.node (.node (.node (.node (.leaf 224396291) (.leaf 190907395)) (.node (.leaf 190972932) (.leaf 157484035))) (.node (.node (.leaf 123995140) (.leaf 23397380)) (.node (.leaf 23462917) (.leaf 57082884)))) (.node (.node (.node (.leaf 191366148) (.leaf 57213958)) (.node (.leaf 157942788) (.leaf 23790598))) (.node (.node (.leaf 23856133) (.leaf 1084883718)) (.node (.leaf 57541637) (.leaf 191824902))))) (.node (.node (.node (.node (.leaf 191890437) (.leaf 158401541)) (.node (.leaf 57803783) (.leaf 24314886))) (.node (.node (.leaf 24380422) (.leaf 58000390)) (.node (.leaf 1085342471) (.leaf 192349189)))) (.node (.node (.node (.leaf 158860292) (.leaf 24708102)) (.node (.leaf 24773637) (.leaf 226165764))) (.node (.node (.leaf 58459141) (.leaf 192742405)) (.node (.leaf 192807940) (.leaf 125764613)))))))))
private theorem s2NodupOk_5 : checkNodup (s2Orbs_5.map Prod.fst) = true := rfl
private theorem s2DepOk_5 : checkBFSDep s2Cols_5 s2Bfs_5 (s2Orbs_5.map Prod.fst) = true := rfl
private theorem s2MultOk_5 : checkBFSMult s2Bfs_5 s2Orbs_5 = true := rfl
private theorem s2LtOk_5 : s2Orbs_5.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_5 (isRed : Bool) :
    pairSumA isRed 27 = s2Orbs_5.foldl (fun acc p => acc + p.2 * innerPair isRed 27 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 27 (genU_0.apply b) = innerPair isRed 27 b := fun b hb => linInv_innerPair_stab 2 1 4 16 8 32 64 128 genU_ok_0 isRed 27 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 27 (genU_16.apply b) = innerPair isRed 27 b := fun b hb => linInv_innerPair_stab 6 2 3 34 61 10 64 128 genU_ok_16 isRed 27 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 27 (genU_2.apply b) = innerPair isRed 27 b := fun b hb => linInv_innerPair_stab 8 2 4 1 16 32 64 128 genU_ok_2 isRed 27 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 27 (genU_3.apply b) = innerPair isRed 27 b := fun b hb => linInv_innerPair_stab 1 2 4 79 87 103 64 199 genU_ok_3 isRed 27 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 27 (genU_4.apply b) = innerPair isRed 27 b := fun b hb => linInv_innerPair_stab 1 2 4 8 16 32 192 128 genU_ok_4 isRed 27 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_5, ∀ b < 256, innerPair isRed 27 (g.apply b) = innerPair isRed 27 b := by
    intro g hg
    simp only [s2Cols_5, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  exact bfs_forest_from_checks (innerPair isRed 27) s2Cols_5 hinv s2Bfs_5 s2Orbs_5 s2NodupOk_5 s2DepOk_5 s2MultOk_5

def s2Cols_6 : List LinCols := [genU_0, genU_1, genU_2, genU_3, genU_5]
def s2Orbs_6 : List (Nat × Nat) := [(0, 1), (1, 48), (7, 12), (9, 12), (11, 48), (27, 3), (64, 1), (91, 3), (128, 12), (129, 48), (135, 12), (137, 4), (139, 48), (201, 4)]
def s2Bfs_6 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 16842753) (.leaf 17433090))) (.node (.node (.leaf 19005701) (.leaf 16843777)) (.node (.leaf 16909314) (.leaf 117899264)))) (.node (.node (.node (.leaf 16843265) (.leaf 151584768)) (.node (.leaf 16843009) (.leaf 185270272))) (.node (.node (.leaf 17302530) (.leaf 189399813)) (.node (.leaf 117899777) (.leaf 185271297))))) (.node (.node (.node (.node (.leaf 17301506) (.leaf 17432578)) (.node (.leaf 151584769) (.leaf 185270273))) (.node (.node (.leaf 17826819) (.leaf 118358018)) (.node (.leaf 186450181) (.leaf 185795586)))) (.node (.node (.node (.leaf 17891843) (.leaf 186253315)) (.node (.leaf 185795074) (.leaf 454754304))) (.node (.node (.leaf 118817283) (.leaf 186188804)) (.node (.leaf 186254339) (.leaf 18088196)))))) (.node (.node (.node (.node (.node (.leaf 17170691) (.leaf 17563907)) (.node (.leaf 20775940) (.leaf 120193538))) (.node (.node (.leaf 155124739) (.leaf 187564292)) (.node (.leaf 190907139) (.leaf 187564548)))) (.node (.node (.node (.leaf 17105154) (.leaf 185532674)) (.node (.leaf 117899521) (.leaf 187958277))) (.node (.node (.leaf 186974725) (.leaf 456523778)) (.node (.leaf 188022787) (.leaf 20381700))))) (.node (.node (.node (.node (.leaf 19398659) (.leaf 120193026)) (.node (.leaf 187236355) (.leaf 187433990))) (.node (.node (.leaf 186188036) (.leaf 185794818)) (.node (.leaf 454754561) (.leaf 17891587)))) (.node (.node (.node (.leaf 120652291) (.leaf 187040772)) (.node (.leaf 186975237) (.leaf 18875396))) (.node (.node (.leaf 188023299) (.leaf 17826051)) (.node (.leaf 20382212) (.leaf 152174850))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 189072387)) (.node (.leaf 189137924) (.leaf 189268227))) (.node (.node (.leaf 190972164) (.leaf 189530626)) (.node (.leaf 189071363) (.leaf 156107266)))) (.node (.node (.node (.leaf 189531138) (.leaf 118358786)) (.node (.leaf 188809476) (.leaf 21955587))) (.node (.node (.leaf 185271041) (.leaf 17433346)) (.node (.leaf 151585537) (.leaf 17302274))))) (.node (.node (.node (.node (.leaf 190055427) (.leaf 192348421)) (.node (.leaf 118817539) (.leaf 22479876))) (.node (.node (.leaf 185795330) (.leaf 152175362)) (.node (.leaf 17892099) (.leaf 17826563)))) (.node (.node (.node (.leaf 192807172) (.leaf 22873093)) (.node (.leaf 22938629) (.leaf 1532690432))) (.node (.node (.leaf 156566019) (.leaf 22413572)) (.node (.leaf 22479364) (.leaf 190054659)))))) (.node (.node (.node (.node (.node (.leaf 189137156) (.leaf 189530370)) (.node (.leaf 190906371) (.leaf 156107010))) (.node (.node (.leaf 119735043) (.leaf 24773637)) (.node (.leaf 18940676) (.leaf 18875140)))) (.node (.node (.node (.leaf 190906883) (.leaf 21954819)) (.node (.leaf 157483523) (.leaf 21823747))) (.node (.node (.leaf 23527685) (.leaf 1534459906)) (.node (.leaf 23527941) (.leaf 191890437))))) (.node (.node (.node (.node (.leaf 191365124) (.leaf 158859780)) (.node (.leaf 23658500) (.leaf 23789572))) (.node (.node (.leaf 23790596) (.leaf 22216965)) (.node (.leaf 1532690689) (.leaf 191366148)))) (.node (.node (.node (.leaf 155124483) (.leaf 20841221)) (.node (.leaf 20775684) (.leaf 188482308))) (.node (.node (.leaf 23528453) (.leaf 189792516)) (.node (.leaf 190907395) (.leaf 121111300)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2155872256) (.leaf 2172715008)) (.node (.leaf 2172715009) (.leaf 2173305346))) (.node (.node (.leaf 2174877957) (.leaf 2172716033)) (.node (.leaf 2172781570) (.leaf 2273771520)))) (.node (.node (.node (.leaf 2172715521) (.leaf 2307457024)) (.node (.leaf 2172715265) (.leaf 2341142528))) (.node (.node (.leaf 2173174786) (.leaf 2343239942)) (.node (.leaf 2273772033) (.leaf 2341143553))))) (.node (.node (.node (.node (.leaf 2173173762) (.leaf 2173304834)) (.node (.leaf 2307457025) (.leaf 2341142529))) (.node (.node (.leaf 2173699075) (.leaf 2274230274)) (.node (.leaf 2342322437) (.leaf 2341667842)))) (.node (.node (.node (.leaf 2173764099) (.leaf 2342125571)) (.node (.leaf 2341667330) (.leaf 2159411461))) (.node (.node (.leaf 2274689539) (.leaf 2342061060)) (.node (.leaf 2342126595) (.leaf 2173960452)))))) (.node (.node (.node (.node (.node (.leaf 2173042947) (.leaf 2173436163)) (.node (.leaf 2176648196) (.leaf 2276065794))) (.node (.node (.leaf 2310996995) (.leaf 2343436548)) (.node (.leaf 2342846469) (.leaf 2343436804)))) (.node (.node (.node (.leaf 2172977410) (.leaf 2341404930)) (.node (.leaf 2273771777) (.leaf 2343830533))) (.node (.node (.leaf 2342846981) (.leaf 2162819843)) (.node (.leaf 2343895043) (.leaf 2179465988))))) (.node (.node (.node (.node (.leaf 2175270915) (.leaf 2276065282)) (.node (.leaf 2343108611) (.leaf 2343306246))) (.node (.node (.leaf 2342060292) (.leaf 2341667074)) (.node (.leaf 2163278596) (.leaf 2173763843)))) (.node (.node (.node (.leaf 2276524547) (.leaf 2343698692)) (.node (.leaf 2342847493) (.leaf 2174747652))) (.node (.node (.leaf 2343895555) (.leaf 2173698307)) (.node (.leaf 2176254468) (.leaf 2308047106))))))) (.node (.node (.node (.node (.node (.node (.leaf 2273772289) (.leaf 2177172483)) (.node (.leaf 2177238018) (.leaf 2177368325))) (.node (.node (.leaf 2172846851) (.leaf 2172781314)) (.node (.leaf 2172715777) (.leaf 2155873025)))) (.node (.node (.node (.leaf 2177631236) (.leaf 3385393152)) (.node (.leaf 2176909572) (.leaf 2345600006))) (.node (.node (.leaf 2177171971) (.leaf 2346057733)) (.node (.leaf 2160525826) (.leaf 2347303173))))) (.node (.node (.node (.node (.leaf 2178155525) (.leaf 2180448517)) (.node (.leaf 3385393153) (.leaf 2348089605))) (.node (.node (.leaf 2177630212) (.leaf 2160984067)) (.node (.leaf 2346516740) (.leaf 2346582533)))) (.node (.node (.node (.leaf 2174681861) (.leaf 2346517508)) (.node (.leaf 2346583045) (.leaf 2281046276))) (.node (.node (.leaf 2161443332) (.leaf 2342126339)) (.node (.leaf 2342060804) (.leaf 2174223108)))))) (.node (.node (.node (.node (.node (.leaf 2177237250) (.leaf 2179465732)) (.node (.leaf 2177106180) (.leaf 2162819587))) (.node (.node (.leaf 3388933123) (.leaf 2347630852)) (.node (.leaf 2348352517) (.leaf 2347631108)))) (.node (.node (.node (.leaf 2177171715) (.leaf 2343437060)) (.node (.leaf 2160525570) (.leaf 2343305990))) (.node (.node (.leaf 2347041285) (.leaf 2276066050)) (.node (.leaf 2343109379) (.leaf 2175271683))))) (.node (.node (.node (.node (.leaf 2179465220) (.leaf 2162819075)) (.node (.leaf 2343895811) (.leaf 2343830277))) (.node (.node (.leaf 2346254597) (.leaf 2343699204)) (.node (.leaf 2276524803) (.leaf 2179466244)))) (.node (.node (.node (.leaf 2163278340) (.leaf 2347892996)) (.node (.leaf 2348351493) (.leaf 2178941955))) (.node (.node (.leaf 2348089861) (.leaf 2179073029)) (.node (.leaf 2179007493) (.leaf 3385983234)))))))))
private theorem s2NodupOk_6 : checkNodup (s2Orbs_6.map Prod.fst) = true := rfl
private theorem s2DepOk_6 : checkBFSDep s2Cols_6 s2Bfs_6 (s2Orbs_6.map Prod.fst) = true := rfl
private theorem s2MultOk_6 : checkBFSMult s2Bfs_6 s2Orbs_6 = true := rfl
private theorem s2LtOk_6 : s2Orbs_6.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_6 (isRed : Bool) :
    pairSumA isRed 64 = s2Orbs_6.foldl (fun acc p => acc + p.2 * innerPair isRed 64 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 64 (genU_0.apply b) = innerPair isRed 64 b := fun b hb => linInv_innerPair_stab 2 1 4 16 8 32 64 128 genU_ok_0 isRed 64 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 64 (genU_1.apply b) = innerPair isRed 64 b := fun b hb => linInv_innerPair_stab 10 2 34 3 61 6 64 128 genU_ok_1 isRed 64 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 64 (genU_2.apply b) = innerPair isRed 64 b := fun b hb => linInv_innerPair_stab 8 2 4 1 16 32 64 128 genU_ok_2 isRed 64 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 64 (genU_3.apply b) = innerPair isRed 64 b := fun b hb => linInv_innerPair_stab 1 2 4 79 87 103 64 199 genU_ok_3 isRed 64 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 64 (genU_5.apply b) = innerPair isRed 64 b := fun b hb => linInv_innerPair_stab 5 6 4 12 20 59 64 128 genU_ok_5 isRed 64 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_6, ∀ b < 256, innerPair isRed 64 (g.apply b) = innerPair isRed 64 b := by
    intro g hg
    simp only [s2Cols_6, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  exact bfs_forest_from_checks (innerPair isRed 64) s2Cols_6 hinv s2Bfs_6 s2Orbs_6 s2NodupOk_6 s2DepOk_6 s2MultOk_6

def s2Cols_7 : List LinCols := [genU_5, genU_1, genU_8, genU_3, genU_4]
def s2Orbs_7 : List (Nat × Nat) := [(0, 1), (1, 48), (2, 48), (7, 16), (9, 24), (11, 48), (19, 48), (27, 3), (64, 16), (137, 1), (146, 3)]
def s2Bfs_7 : Tree256 Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16842752)) (.node (.leaf 33685504) (.leaf 17891845))) (.node (.node (.leaf 35782916) (.leaf 16842753)) (.node (.leaf 33685505) (.leaf 117899264)))) (.node (.node (.node (.leaf 16974086) (.leaf 151584768)) (.node (.leaf 16843009) (.leaf 185270272))) (.node (.node (.leaf 18940165) (.leaf 187367684)) (.node (.leaf 119734532) (.leaf 185270273))))) (.node (.node (.node (.node (.leaf 33686017) (.leaf 20381956)) (.node (.leaf 155123973) (.leaf 320012288))) (.node (.node (.leaf 33948162) (.leaf 117899777)) (.node (.leaf 186450179) (.leaf 320012289)))) (.node (.node (.node (.leaf 17433090) (.leaf 185270785)) (.node (.leaf 322699524) (.leaf 454754304))) (.node (.node (.leaf 118358533) (.leaf 185532930)) (.node (.leaf 320471045) (.leaf 34865411)))))) (.node (.node (.node (.node (.node (.leaf 33947906) (.leaf 20840452)) (.node (.leaf 37552131) (.leaf 120652291))) (.node (.node (.leaf 157483779) (.leaf 321782019)) (.node (.leaf 187957763) (.leaf 322241026)))) (.node (.node (.node (.leaf 17105154) (.leaf 185532674)) (.node (.leaf 117899521) (.leaf 187957251))) (.node (.node (.leaf 321323267) (.leaf 456523778)) (.node (.leaf 322240514) (.leaf 37552643))))) (.node (.node (.node (.node (.leaf 37421316) (.leaf 120193026)) (.node (.leaf 187236355) (.leaf 321650692))) (.node (.node (.leaf 186188034) (.leaf 320012545)) (.node (.leaf 454754561) (.leaf 19398659)))) (.node (.node (.node (.leaf 120193538) (.leaf 187826436)) (.node (.leaf 326959876) (.leaf 35651587))) (.node (.node (.leaf 321782275) (.leaf 34603266)) (.node (.leaf 18350339) (.leaf 158860036))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077936128) (.leaf 189399302)) (.node (.leaf 324010499) (.leaf 189268227))) (.node (.node (.leaf 325189893) (.leaf 191365383)) (.node (.leaf 324272642) (.leaf 157942021)))) (.node (.node (.node (.leaf 185533186) (.leaf 118358789)) (.node (.leaf 185402117) (.leaf 17564422))) (.node (.node (.leaf 185271041) (.leaf 17433346)) (.node (.leaf 151585537) (.leaf 17302279))))) (.node (.node (.node (.node (.leaf 320275202) (.leaf 185991940)) (.node (.leaf 118817538) (.leaf 34865923))) (.node (.node (.leaf 320013057) (.leaf 155648518)) (.node (.leaf 17892101) (.leaf 34603778)))) (.node (.node (.node (.leaf 192807172) (.leaf 24379653)) (.node (.leaf 41681157) (.leaf 1088095239))) (.node (.node (.leaf 156107266) (.leaf 22413574)) (.node (.leaf 39452678) (.leaf 324272386)))))) (.node (.node (.node (.node (.node (.leaf 321323779) (.leaf 189530370)) (.node (.leaf 326959108) (.leaf 156107010))) (.node (.node (.leaf 119735044) (.leaf 35783428)) (.node (.leaf 18940677) (.leaf 35652355)))) (.node (.node (.node (.leaf 192348166) (.leaf 24248326)) (.node (.leaf 158859780) (.leaf 21823747))) (.node (.node (.leaf 40304900) (.leaf 1089274885)) (.node (.leaf 41681413) (.leaf 326959620))))) (.node (.node (.node (.node (.leaf 325190149) (.leaf 157483523)) (.node (.leaf 24707333) (.leaf 40632325))) (.node (.node (.leaf 23789572) (.leaf 40305156)) (.node (.leaf 1089864710) (.leaf 189858053)))) (.node (.node (.node (.leaf 157483011) (.leaf 20841220)) (.node (.leaf 37552899) (.leaf 322700036))) (.node (.node (.leaf 37421828) (.leaf 324010243)) (.node (.leaf 190906371) (.leaf 121111299)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 164037383) (.leaf 331744004)) (.node (.leaf 197460745) (.leaf 331612935))) (.node (.node (.leaf 197329669) (.leaf 331481861)) (.node (.leaf 197198600) (.leaf 1086325506)))) (.node (.node (.node (.leaf 327352584) (.leaf 2307457024)) (.node (.leaf 328729093) (.leaf 43581961))) (.node (.node (.leaf 329318663) (.leaf 44761351)) (.node (.leaf 1084424454) (.leaf 43844104))))) (.node (.node (.node (.node (.leaf 196935944) (.leaf 327352840)) (.node (.leaf 2459041792) (.leaf 28639496))) (.node (.node (.leaf 194969863) (.leaf 1082589699)) (.node (.leaf 43843848) (.leaf 26411017)))) (.node (.node (.node (.leaf 333382404) (.leaf 48104200)) (.node (.leaf 31261448) (.leaf 165413636))) (.node (.node (.leaf 1083048455) (.leaf 47842055)) (.node (.leaf 30999303) (.leaf 198705926)))))) (.node (.node (.node (.node (.node (.leaf 196804617) (.leaf 331218950)) (.node (.leaf 193200390) (.leaf 1085342213))) (.node (.node (.leaf 2461990914) (.leaf 28180745)) (.node (.leaf 45351432) (.leaf 28049670)))) (.node (.node (.node (.leaf 334430982) (.leaf 49152775)) (.node (.leaf 1082589443) (.leaf 49021702))) (.node (.node (.leaf 32178949) (.leaf 166331142)) (.node (.leaf 32047880) (.leaf 199754504))))) (.node (.node (.node (.node (.leaf 200737543) (.leaf 1084882948)) (.node (.leaf 49611526) (.leaf 32768774))) (.node (.node (.leaf 49480455) (.leaf 32637703)) (.node (.leaf 166789893) (.leaf 334496519)))) (.node (.node (.node (.leaf 1084883460) (.leaf 44761607)) (.node (.leaf 27590666) (.leaf 196083976))) (.node (.node (.leaf 27721735) (.leaf 195166215)) (.node (.leaf 328728837) (.leaf 2459042049))))))) (.node (.node (.node (.node (.node (.node (.leaf 1077937153) (.leaf 188810247)) (.node (.leaf 323093508) (.leaf 188941316))) (.node (.node (.leaf 323224582) (.leaf 189072392)) (.node (.leaf 323355651) (.leaf 155649030)))) (.node (.node (.node (.leaf 189268995) (.leaf 122225670)) (.node (.leaf 189400070) (.leaf 21693447))) (.node (.node (.leaf 189531138) (.leaf 21824515)) (.node (.leaf 156107778) (.leaf 21955592))))) (.node (.node (.node (.node (.leaf 324011011) (.leaf 189858821)) (.node (.leaf 122815491) (.leaf 38994948))) (.node (.node (.leaf 324273154) (.leaf 156566535)) (.node (.leaf 22414342) (.leaf 39257091)))) (.node (.node (.node (.leaf 190317573) (.leaf 22610950)) (.node (.leaf 39453702) (.leaf 1089863942))) (.node (.node (.leaf 157025283) (.leaf 22873095)) (.node (.leaf 39715847) (.leaf 324994051)))))) (.node (.node (.node (.node (.node (.leaf 325059588) (.leaf 190907395)) (.node (.leaf 325190661) (.leaf 157484035))) (.node (.node (.leaf 123995141) (.leaf 40174597)) (.node (.leaf 23462918) (.leaf 40305668)))) (.node (.node (.node (.leaf 191366151) (.leaf 23659527)) (.node (.leaf 157942789) (.leaf 23790596))) (.node (.node (.leaf 40633349) (.leaf 1084883716)) (.node (.leaf 40764422) (.leaf 326042629))))) (.node (.node (.node (.node (.leaf 326108166) (.leaf 158401540)) (.node (.leaf 24249350) (.leaf 41092102))) (.node (.node (.leaf 24380421) (.leaf 41223173)) (.node (.leaf 1085342469) (.leaf 192349190)))) (.node (.node (.node (.leaf 158860292) (.leaf 24708101)) (.node (.leaf 41550852) (.leaf 326829061))) (.node (.node (.leaf 41681925) (.leaf 326960132)) (.node (.leaf 192807940) (.leaf 125764612)))))))))
private theorem s2NodupOk_7 : checkNodup (s2Orbs_7.map Prod.fst) = true := rfl
private theorem s2DepOk_7 : checkBFSDep s2Cols_7 s2Bfs_7 (s2Orbs_7.map Prod.fst) = true := rfl
private theorem s2MultOk_7 : checkBFSMult s2Bfs_7 s2Orbs_7 = true := rfl
private theorem s2LtOk_7 : s2Orbs_7.all (fun p => decide (p.1 < 256)) = true := rfl
theorem stage2_red_7 (isRed : Bool) :
    pairSumA isRed 137 = s2Orbs_7.foldl (fun acc p => acc + p.2 * innerPair isRed 137 p.1) 0 := by
  have hi0 : ∀ b < 256, innerPair isRed 137 (genU_5.apply b) = innerPair isRed 137 b := fun b hb => linInv_innerPair_stab 5 6 4 12 20 59 64 128 genU_ok_5 isRed 137 (by omega) rfl b hb
  have hi1 : ∀ b < 256, innerPair isRed 137 (genU_1.apply b) = innerPair isRed 137 b := fun b hb => linInv_innerPair_stab 10 2 34 3 61 6 64 128 genU_ok_1 isRed 137 (by omega) rfl b hb
  have hi2 : ∀ b < 256, innerPair isRed 137 (genU_8.apply b) = innerPair isRed 137 b := fun b hb => linInv_innerPair_stab 1 16 4 8 2 32 64 128 genU_ok_8 isRed 137 (by omega) rfl b hb
  have hi3 : ∀ b < 256, innerPair isRed 137 (genU_3.apply b) = innerPair isRed 137 b := fun b hb => linInv_innerPair_stab 1 2 4 79 87 103 64 199 genU_ok_3 isRed 137 (by omega) rfl b hb
  have hi4 : ∀ b < 256, innerPair isRed 137 (genU_4.apply b) = innerPair isRed 137 b := fun b hb => linInv_innerPair_stab 1 2 4 8 16 32 192 128 genU_ok_4 isRed 137 (by omega) rfl b hb
  have hinv : ∀ g ∈ s2Cols_7, ∀ b < 256, innerPair isRed 137 (g.apply b) = innerPair isRed 137 b := by
    intro g hg
    simp only [s2Cols_7, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hi0
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  exact bfs_forest_from_checks (innerPair isRed 137) s2Cols_7 hinv s2Bfs_7 s2Orbs_7 s2NodupOk_7 s2DepOk_7 s2MultOk_7

def rowSumBase (isRed : Bool) (a : Nat) (orbs : List (Nat × Nat)) : Nat :=
  orbs.foldl (fun acc p => acc + p.2 * evalPairMask isRed a p.1) 0

def sumBase (isRed : Bool) : Nat :=
  256 * (1 * rowSumBase isRed 0 s2Orbs_0 + 96 * rowSumBase isRed 1 s2Orbs_1 + 16 * rowSumBase isRed 7 s2Orbs_2 + 24 * rowSumBase isRed 9 s2Orbs_3 + 96 * rowSumBase isRed 11 s2Orbs_4 + 3 * rowSumBase isRed 27 s2Orbs_5 + 16 * rowSumBase isRed 64 s2Orbs_6 + 4 * rowSumBase isRed 137 s2Orbs_7)

theorem homK5_256_eq_sumBase (isRed : Bool) :
    homK5 256 (wEntry isRed) = sumBase isRed := by
  rw [homK5_256_cayley isRed, stage1_reduction isRed]
  unfold sumBase rowSumBase
  apply congrArg (256 * ·)
  simp only [stage1Orbs, List.foldl_cons, List.foldl_nil, Nat.zero_add,
    stage2_red_0, stage2_red_1, stage2_red_2, stage2_red_3,
    stage2_red_4, stage2_red_5, stage2_red_6, stage2_red_7,
    foldl_innerPair_eq_evalPairMask isRed 0 (by omega) s2Orbs_0 s2LtOk_0,
    foldl_innerPair_eq_evalPairMask isRed 1 (by omega) s2Orbs_1 s2LtOk_1,
    foldl_innerPair_eq_evalPairMask isRed 7 (by omega) s2Orbs_2 s2LtOk_2,
    foldl_innerPair_eq_evalPairMask isRed 9 (by omega) s2Orbs_3 s2LtOk_3,
    foldl_innerPair_eq_evalPairMask isRed 11 (by omega) s2Orbs_4 s2LtOk_4,
    foldl_innerPair_eq_evalPairMask isRed 27 (by omega) s2Orbs_5 s2LtOk_5,
    foldl_innerPair_eq_evalPairMask isRed 64 (by omega) s2Orbs_6 s2LtOk_6,
    foldl_innerPair_eq_evalPairMask isRed 137 (by omega) s2Orbs_7 s2LtOk_7]

/-! ## Section 7: V_0 Gauge-Translation Reduction for `quarticC4Int` & 512-Part Graphon `R512` -/

theorem c4UnitAt_gauge (isRed : Bool) (x0 t : Nat) (hx0 : x0 < 256) (ht : t < 256)
    (ht0 : parity8 (t &&& 73) = false) :
    c4UnitAt isRed (x0 ^^^ t) = c4UnitAt isRed x0 := by
  unfold c4UnitAt
  have hlt : ∀ x < 256, x ^^^ t < 256 := fun x hx => Nat.xor_lt_two_pow (n := 8) hx ht
  have hinv : ∀ x < 256, (x ^^^ t) ^^^ t = x := fun x _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [← finSumInt_involution 256 (fun x => x ^^^ t) hlt hinv]
  apply finSumInt_congr; intro x1 hx1
  rw [← finSumInt_involution 256 (fun x => x ^^^ t) hlt hinv]
  apply finSumInt_congr; intro x2 hx2
  rw [← finSumInt_involution 256 (fun x => x ^^^ t) hlt hinv]
  apply finSumInt_congr; intro x3 hx3
  rw [← finSumInt_involution 256 (fun x => x ^^^ t) hlt hinv]
  apply finSumInt_congr; intro e he
  have hxor_inv : ∀ u v, (u ^^^ t) ^^^ (v ^^^ t) = u ^^^ v := fun u v => by
    apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
    cases u.testBit j <;> cases v.testBit j <;> cases t.testBit j <;> rfl
  have hW : ∀ u v, R0Int isRed (u ^^^ t) (v ^^^ t) = R0Int isRed u v := fun u v => by
    unfold R0Int wEntry; dsimp only; rw [hxor_inv]
  unfold c4TermInt
  simp only [hW]
  -- Now compare the 4-factor AUnit product!
  have hA4 : AUnit (x0 ^^^ t) (x1 ^^^ t) * AUnit (x1 ^^^ t) (x2 ^^^ t) *
             AUnit (x2 ^^^ t) (x3 ^^^ t) * AUnit (x3 ^^^ t) (x0 ^^^ t) =
             AUnit x0 x1 * AUnit x1 x2 * AUnit x2 x3 * AUnit x3 x0 := by
    by_cases hf : fBit (x0 ^^^ x1) = true ∧ fBit (x1 ^^^ x2) = true ∧ fBit (x2 ^^^ x3) = true ∧ fBit (x3 ^^^ x0) = true
    · have ⟨hf01, hf12, hf23, hf30⟩ := hf
      have h01 := fBit_implies_side_ne x0 x1 hx0 hx1 hf01
      have h12 := fBit_implies_side_ne x1 x2 hx1 hx2 hf12
      have h23 := fBit_implies_side_ne x2 x3 hx2 hx3 hf23
      have hsg := c4_sigNeg_gauge x0 x1 x2 x3 t ht0 h01 h12 h23
      have hprod_sign : ∀ a b c d : Bool,
          (if a then (-1 : Int) else 1) * (if b then -1 else 1) * (if c then -1 else 1) * (if d then -1 else 1) =
          if ((a != b) != (c != d)) then -1 else 1 := by
        intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      unfold AUnit
      simp only [hx0, hx1, hx2, hx3, hlt x0 hx0, hlt x1 hx1, hlt x2 hx2, hlt x3 hx3,
        hxor_inv, hf01, hf12, hf23, hf30, decide_true, Bool.and_self, ↓reduceIte]
      rw [hprod_sign, hprod_sign, hsg]
    · have hzero : ∀ u0 u1 u2 u3, u0 < 256 → u1 < 256 → u2 < 256 → u3 < 256 →
          fBit (u0 ^^^ u1) = fBit (x0 ^^^ x1) → fBit (u1 ^^^ u2) = fBit (x1 ^^^ x2) →
          fBit (u2 ^^^ u3) = fBit (x2 ^^^ x3) → fBit (u3 ^^^ u0) = fBit (x3 ^^^ x0) →
          AUnit u0 u1 * AUnit u1 u2 * AUnit u2 u3 * AUnit u3 u0 = 0 := by
        intro u0 u1 u2 u3 _ _ _ _ e01 e12 e23 e30
        unfold AUnit
        cases h0 : fBit (x0 ^^^ x1) <;> cases h1 : fBit (x1 ^^^ x2) <;>
        cases h2 : fBit (x2 ^^^ x3) <;> cases h3 : fBit (x3 ^^^ x0) <;> simp_all
      rw [hzero (x0 ^^^ t) (x1 ^^^ t) (x2 ^^^ t) (x3 ^^^ t) (hlt x0 hx0) (hlt x1 hx1) (hlt x2 hx2) (hlt x3 hx3)
            (by rw [hxor_inv]) (by rw [hxor_inv]) (by rw [hxor_inv]) (by rw [hxor_inv]),
          hzero x0 x1 x2 x3 hx0 hx1 hx2 hx3 rfl rfl rfl rfl]
  rw [hA4]

theorem quarticC4Int_eq_eval (isRed : Bool) :
    quarticC4Int 256 (R0Int isRed) ARed =
    128 * (Int.ofNat A_AMP) ^ 4 * (evalC4At isRed 0 + evalC4At isRed 1) := by
  have hscale : ∀ x0 x1 x2 x3 e,
      c4TermInt (R0Int isRed) ARed x0 x1 x2 x3 e =
      (Int.ofNat A_AMP) ^ 4 * c4TermInt (R0Int isRed) AUnit x0 x1 x2 x3 e := by
    intro x0 x1 x2 x3 e
    unfold c4TermInt ARed
    have hp4 : (Int.ofNat A_AMP) ^ 4 = Int.ofNat A_AMP * Int.ofNat A_AMP * Int.ofNat A_AMP * Int.ofNat A_AMP := rfl
    rw [hp4]; ac_rfl
  have hq_unit : quarticC4Int 256 (R0Int isRed) ARed =
      (Int.ofNat A_AMP) ^ 4 * finSumInt 256 (c4UnitAt isRed) := by
    unfold quarticC4Int c4UnitAt
    simp only [hscale, finSumInt_mul_left]
  rw [hq_unit]
  have hconst : ∀ x0 < 256,
      c4UnitAt isRed x0 = if parity8 (x0 &&& 73) then c4UnitAt isRed 1 else c4UnitAt isRed 0 := by
    intro x0 hx0
    cases hs : parity8 (x0 &&& 73) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := c4UnitAt_gauge isRed x0 x0 hx0 hx0 hs
      rw [Nat.xor_self] at h; exact h.symm
    | true =>
      simp only [↓reduceIte]
      have ht_lt : x0 ^^^ 1 < 256 := Nat.xor_lt_two_pow (n := 8) hx0 (by omega)
      have ht0 : parity8 ((x0 ^^^ 1) &&& 73) = false := by
        rw [parity8_xor_and x0 1 73 (by omega), hs]; rfl
      have h := c4UnitAt_gauge isRed x0 (x0 ^^^ 1) hx0 ht_lt ht0
      have h1 : x0 ^^^ (x0 ^^^ 1) = 1 := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [h1] at h; exact h.symm
  rw [finSumInt_congr hconst]
  have hsplit : ∀ x0, (if parity8 (x0 &&& 73) then c4UnitAt isRed 1 else c4UnitAt isRed 0) =
      Int.ofNat (if parity8 (x0 &&& 73) then 1 else 0) * c4UnitAt isRed 1 +
      Int.ofNat (if parity8 (x0 &&& 73) then 0 else 1) * c4UnitAt isRed 0 := by
    intro x0; cases parity8 (x0 &&& 73) <;> simp
  simp only [hsplit, finSumInt_add, finSumInt_mul_right, ← finSum_ofNat]
  have hc1 : finSum 256 (fun x => if parity8 (x &&& 73) then 1 else 0) = 128 := by
    rw [← sumPow2_256]; rfl
  have hc0 : finSum 256 (fun x => if parity8 (x &&& 73) then 0 else 1) = 128 := by
    rw [← sumPow2_256]; rfl
  rw [hc1, hc0, ← evalC4At_eq isRed 0 (by omega), ← evalC4At_eq isRed 1 (by omega)]
  change (Int.ofNat A_AMP) ^ 4 * (128 * evalC4At isRed 1 + 128 * evalC4At isRed 0) = _
  rw [← Int.mul_add, Int.add_comm (evalC4At isRed 1) (evalC4At isRed 0)]; ac_rfl

/-- Our new 512-part Rank-2 Bilinear Non-Cayley Balanced Sign-Refinement graphon `R512`,
    with all entries in `{0, 58, 188}` out of `D_DEN = 188`. -/
def R512 (u v : Nat) : Nat :=
  let x := if u < 256 then u else u - 256
  let y := if v < 256 then v else v - 256
  let sameHalf := decide (256 ≤ u) == decide (256 ≤ v)
  let z := x ^^^ y
  if hBit z then D_DEN
  else if fBit z then
    if sameHalf != sigNeg x y then D_DEN else 58
  else 0

theorem R512_le (u v : Nat) : R512 u v ≤ D_DEN := by
  unfold R512 D_DEN
  dsimp only
  cases hBit ((if u < 256 then u else u - 256) ^^^ (if v < 256 then v else v - 256))
  · cases fBit ((if u < 256 then u else u - 256) ^^^ (if v < 256 then v else v - 256))
    · simp
    · cases ((decide (256 ≤ u) == decide (256 ≤ v)) != sigNeg (if u < 256 then u else u - 256) (if v < 256 then v else v - 256)) <;> simp
  · simp

theorem R512_ofNat_eq_Wlift (u v : Nat) (hu : u < 512) (hv : v < 512) :
    Int.ofNat (R512 u v) = Wlift 256 (R0Int true) ARed u v := by
  unfold R512 Wlift R0Int ARed AUnit wEntry sgnB
  let x := if u < 256 then u else u - 256
  let y := if v < 256 then v else v - 256
  have hx : x < 256 := by dsimp only [x]; split <;> omega
  have hy : y < 256 := by dsimp only [y]; split <;> omega
  have hlt : x ^^^ y < 256 := Nat.xor_lt_two_pow (n := 8) hx hy
  have hdisj := hBit_fBit_disj (x ^^^ y) hlt
  change Int.ofNat (if hBit (x ^^^ y) then D_DEN else if fBit (x ^^^ y) then if (decide (256 ≤ u) == decide (256 ≤ v)) != sigNeg x y then D_DEN else 58 else 0) =
    Int.ofNat (if hBit (x ^^^ y) then D_DEN else if fBit (x ^^^ y) then P_NUM else 0) +
    (if decide (256 ≤ u) == decide (256 ≤ v) then 1 else -1) *
      (Int.ofNat A_AMP * if decide (x < 256) && decide (y < 256) && fBit (x ^^^ y) then if sigNeg x y then -1 else 1 else 0)
  simp only [hx, hy, decide_true, Bool.true_and]
  cases hh : hBit (x ^^^ y) <;> cases hf : fBit (x ^^^ y)
  · simp
  · cases (decide (256 ≤ u) == decide (256 ≤ v)) <;> cases sigNeg x y <;> rfl
  · simp
  · rw [hh, hf] at hdisj; cases hdisj

theorem B512_ofNat_eq_Wlift (u v : Nat) (hu : u < 512) (hv : v < 512) :
    Int.ofNat (D_DEN - R512 u v) = Wlift 256 (R0Int false) (fun x y => -ARed x y) u v := by
  unfold R512 Wlift R0Int ARed AUnit wEntry sgnB
  let x := if u < 256 then u else u - 256
  let y := if v < 256 then v else v - 256
  have hx : x < 256 := by dsimp only [x]; split <;> omega
  have hy : y < 256 := by dsimp only [y]; split <;> omega
  have hlt : x ^^^ y < 256 := Nat.xor_lt_two_pow (n := 8) hx hy
  have hdisj := hBit_fBit_disj (x ^^^ y) hlt
  change Int.ofNat (D_DEN - (if hBit (x ^^^ y) then D_DEN else if fBit (x ^^^ y) then if (decide (256 ≤ u) == decide (256 ≤ v)) != sigNeg x y then D_DEN else 58 else 0)) =
    Int.ofNat (if fBit (x ^^^ y) then A_AMP else if hBit (x ^^^ y) then 0 else D_DEN) +
    (if decide (256 ≤ u) == decide (256 ≤ v) then 1 else -1) *
      -(Int.ofNat A_AMP * if decide (x < 256) && decide (y < 256) && fBit (x ^^^ y) then if sigNeg x y then -1 else 1 else 0)
  simp only [hx, hy, decide_true, Bool.true_and]
  cases hh : hBit (x ^^^ y) <;> cases hf : fBit (x ^^^ y)
  · simp
  · cases (decide (256 ≤ u) == decide (256 ≤ v)) <;> cases sigNeg x y <;> rfl
  · simp
  · rw [hh, hf] at hdisj; cases hdisj

theorem homK5_ofNat (M : Nat) (W : Nat → Nat → Nat) :
    Int.ofNat (homK5 M W) = homK5Int M (fun x y => Int.ofNat (W x y)) := by
  unfold homK5 homK5Int
  simp only [finSum_ofNat]
  apply finSumInt_congr; intro x0 _
  apply finSumInt_congr; intro x1 _
  apply finSumInt_congr; intro x2 _
  apply finSumInt_congr; intro x3 _
  apply finSumInt_congr; intro x4 _
  unfold prod10 prod10Int
  have hmul : ∀ a b : Nat, Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := fun _ _ => rfl
  simp only [hmul]

theorem homK5Int_congr (M : Nat) (W1 W2 : Nat → Nat → Int)
    (h : ∀ x < M, ∀ y < M, W1 x y = W2 x y) :
    homK5Int M W1 = homK5Int M W2 := by
  unfold homK5Int
  apply finSumInt_congr; intro x0 hx0
  apply finSumInt_congr; intro x1 hx1
  apply finSumInt_congr; intro x2 hx2
  apply finSumInt_congr; intro x3 hx3
  apply finSumInt_congr; intro x4 hx4
  unfold prod10Int
  rw [h x0 hx0 x1 hx1, h x0 hx0 x2 hx2, h x0 hx0 x3 hx3, h x0 hx0 x4 hx4,
      h x1 hx1 x2 hx2, h x1 hx1 x3 hx3, h x1 hx1 x4 hx4,
      h x2 hx2 x3 hx3, h x2 hx2 x4 hx4, h x3 hx3 x4 hx4]

theorem quarticC4Int_neg_A (M : Nat) (W0 A : Nat → Nat → Int) :
    quarticC4Int M W0 (fun x y => -A x y) = quarticC4Int M W0 A := by
  unfold quarticC4Int
  apply finSumInt_congr; intro x0 _
  apply finSumInt_congr; intro x1 _
  apply finSumInt_congr; intro x2 _
  apply finSumInt_congr; intro x3 _
  apply finSumInt_congr; intro x4 _
  unfold c4TermInt
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem homK5_R512_formula :
    Int.ofNat (homK5 512 R512) =
      32 * Int.ofNat (sumBase true) +
      480 * (128 * (Int.ofNat A_AMP) ^ 4 * (evalC4At true 0 + evalC4At true 1)) ∧
    Int.ofNat (homK5 512 (fun x y => D_DEN - R512 x y)) =
      32 * Int.ofNat (sumBase false) +
      480 * (128 * (Int.ofNat A_AMP) ^ 4 * (evalC4At false 0 + evalC4At false 1)) := by
  constructor
  · rw [homK5_ofNat 512 R512,
        homK5Int_congr 512 _ (Wlift 256 (R0Int true) ARed) (fun u hu v hv => R512_ofNat_eq_Wlift u v hu hv)]
    have hbip := bipartite_sign_refinement_k5 256 (R0Int true) ARed (fun x => parity8 (x &&& 73))
      (fun x y => by unfold R0Int; rw [wEntry_sym]) ARed_sym ARed_bip
    change homK5Int (2 * 256) (Wlift 256 (R0Int true) ARed) = _
    rw [hbip, quarticC4Int_eq_eval true]
    have hbase : homK5Int 256 (R0Int true) = Int.ofNat (sumBase true) := by
      rw [← homK5_256_eq_sumBase true, homK5_ofNat]; rfl
    rw [hbase]
  · rw [homK5_ofNat 512 (fun x y => D_DEN - R512 x y),
        homK5Int_congr 512 _ (Wlift 256 (R0Int false) (fun x y => -ARed x y)) (fun u hu v hv => B512_ofNat_eq_Wlift u v hu hv)]
    have hbip := bipartite_sign_refinement_k5 256 (R0Int false) (fun x y => -ARed x y)
      (fun x => parity8 (x &&& 73))
      (fun x y => by unfold R0Int; rw [wEntry_sym])
      (fun x y => by rw [ARed_sym])
      (fun x y h => by rw [ARed_bip x y h]; rfl)
    change homK5Int (2 * 256) (Wlift 256 (R0Int false) (fun x y => -ARed x y)) = _
    rw [hbip, quarticC4Int_neg_A, quarticC4Int_eq_eval false]
    have hbase : homK5Int 256 (R0Int false) = Int.ofNat (sumBase false) := by
      rw [← homK5_256_eq_sumBase false, homK5_ofNat]; rfl
    rw [hbase]

end ErdosC89b
