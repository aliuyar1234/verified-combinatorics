import CaccettaHaggkvist.Score6

namespace CaccettaHaggkvist.Canon6
open Density

/-- Evaluate a vector at a large integer base using Horner's rule. -/
def horner (b : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => b * horner b f n + f n

private theorem horner_add (b : Int) (f g : Nat → Int) (n : Nat) :
    horner b (fun i => f i + g i) n = horner b f n + horner b g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [horner, ih, Int.mul_add]; omega

private theorem horner_scale (b a : Int) (f : Nat → Int) (n : Nat) :
    horner b (fun i => a*f i) n = a*horner b f n := by
  induction n with
  | zero => simp [horner]
  | succ n ih => simp only [horner, ih, Int.mul_add]; ac_rfl

private theorem horner_zero (b : Int) (n : Nat) : horner b (fun _ => 0) n = 0 := by
  induction n <;> simp [horner, *]

private theorem horner_rows (b : Int) (l : List α) (f : α → Nat → Int) (n : Nat) :
    horner b (fun i => s l (fun k => f k i)) n = s l (fun k => horner b (f k) n) := by
  induction l with
  | nil => exact horner_zero b n
  | cons a l ih =>
    change horner b (fun i => f a i + s l _) n = horner b (f a) n + s l _
    rw [horner_add, ih]

private theorem horner_inj (b K : Int) (hb : 2*K < b) (hn : 0 ≤ K)
    (f g : Nat → Int) (n : Nat) (hf : ∀ i < n, -K ≤ f i ∧ f i ≤ K)
    (hg : ∀ i < n, -K ≤ g i ∧ g i ≤ K) (eq : horner b f n = horner b g n) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change b * horner b f n + f n = b * horner b g n + g n at eq
    have h₁ := hf n (by omega)
    have h₂ := hg n (by omega)
    have pre : horner b f n = horner b g n := by
      rcases Int.lt_trichotomy (horner b f n) (horner b g n) with lt | eq' | gt
      · have h := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt lt) (show 0 ≤ b by omega)
        rw [Int.mul_add, Int.mul_one] at h; omega
      · exact eq'
      · have h := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt gt) (show 0 ≤ b by omega)
        rw [Int.mul_add, Int.mul_one] at h; omega
    intro i hi
    by_cases e : i = n
    · subst i; rw [pre] at eq; omega
    · exact ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega)) pre i (by omega)

private theorem abs_sum_le (l : List α) (f : α → Int) (M : Nat)
    (h : ∀ k ∈ l, (f k).natAbs ≤ M) : (s l f).natAbs ≤ l.length*M := by
  induction l with
  | nil => simp [s]
  | cons a l ih =>
    change (f a + s l f).natAbs ≤ (l.length+1)*M
    exact Nat.le_trans (Int.natAbs_add_le ..) (by
      have ha := h a (by simp)
      have hl := ih (fun k hk => h k (by simp [hk]))
      rw [Nat.succ_mul]; omega)

def everyNat (n : Nat) (f : Nat → Bool) := (List.range n).all f
theorem everyNat_spec {n} {f : Nat → Bool} (h : everyNat n f = true)
    (i : Nat) (hi : i<n) : f i = true := List.all_eq_true.mp h _ (List.mem_range.mpr hi)

structure LocalGram (rank : Nat) where
  size : Nat
  coef : Nat → Nat → Int
  cached : Nat → Nat → Int
  row : Nat → Int
  radius : Nat
  base : Int

def LocalGram.check {rank} (g : LocalGram rank) : Bool :=
  let K := rank*g.radius*g.radius
  decide ((2*K : Nat) < g.base) &&
  everyNat rank (fun k => decide (g.row k = horner g.base (fun i => g.coef i k) g.size)) &&
  everyNat g.size (fun i =>
    everyNat rank (fun k => decide ((g.coef i k).natAbs ≤ g.radius)) &&
    everyNat g.size (fun j => decide ((g.cached i j).natAbs ≤ K)) &&
    decide (horner g.base (g.cached i) g.size =
      s (List.range rank) (fun k => g.coef i k * g.row k)))

private theorem bound_int {x : Int} {M : Nat} (h : x.natAbs ≤ M) :
    -(M : Int) ≤ x ∧ x ≤ M := by omega

theorem LocalGram.sound {rank} (g : LocalGram rank) (h : g.check = true) (i j)
    (hi : i < g.size) (hj : j < g.size) :
    g.cached i j = s (List.range rank) (fun k => g.coef i k * g.coef j k) := by
  simp only [LocalGram.check, Bool.and_eq_true, decide_eq_true_eq] at h
  let K := rank*g.radius*g.radius
  have row (k) (hk : k < rank) := of_decide_eq_true (everyNat_spec h.1.2 k hk)
  have tests (a) (ha : a < g.size) := everyNat_spec h.2 a ha
  have ti := tests i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ti
  have small (a) (ha : a < g.size) (k) (hk : k<rank) :
      (g.coef a k).natAbs ≤ g.radius := by
    have ht := tests a ha
    simp only [Bool.and_eq_true] at ht
    exact of_decide_eq_true (everyNat_spec ht.1.1 k hk)
  apply horner_inj g.base (K : Int) (by exact_mod_cast h.1.1) (by omega)
    (g.cached i) (fun j => s (List.range rank) (fun k => g.coef i k * g.coef j k)) g.size
    _ _ _ j hj
  · intro k hk
    exact bound_int (of_decide_eq_true (everyNat_spec ti.1.2 k hk))
  · intro a ha
    apply bound_int
    have e := abs_sum_le (List.range rank) (fun k => g.coef i k * g.coef a k)
      (g.radius*g.radius) (fun k hk => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (small i hi _ (List.mem_range.mp hk)) (small a ha _ (List.mem_range.mp hk)))
    simpa [K, Nat.mul_assoc] using e
  · rw [ti.2, horner_rows]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    rw [horner_scale, row k (List.mem_range.mp hk)]

def getSigned (v width k : Nat) : Int :=
  let u := (v >>> (width*k)) % (2^width)
  if u%2=0 then (u/2 : Nat) else -((u/2 : Nat) : Int)-1

def mkGram (rank : Nat) (get : Nat → LocalGram rank) (ok : ∀ t, (get t).check = true) : Gram where
  rank := rank
  coeff t i k := if i < (get t).size then (get t).coef i k else 0
  dot t i j := if i < (get t).size ∧ j < (get t).size then (get t).cached i j else 0
  correct t i j := by
    by_cases hi : i < (get t).size <;> by_cases hj : j < (get t).size
    · simpa [hi,hj] using (get t).sound (ok t) i j hi hj
    all_goals simp [hi,hj,s,List.map_const']

end CaccettaHaggkvist.Canon6
