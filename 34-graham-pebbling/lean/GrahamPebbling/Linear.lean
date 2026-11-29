import GrahamPebbling.WeightFunction

namespace GrahamPebbling.Linear

def dot {n} (w : Fin n → Int) (C : Fin n → Nat) : Int :=
  ((List.finRange n).map fun v => w v * (C v : Int)).sum

theorem dotNat {n} (w C : Fin n → Nat) : dot (fun v => (w v : Int)) C = (score w C : Int) := by
  unfold dot score totalPebbles; induction List.finRange n with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem dotAdd {n} (a b : Fin n → Int) (C : Fin n → Nat) :
    dot (fun v => a v + b v) C = dot a C + dot b C := by
  unfold dot; induction List.finRange n with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Int.add_mul] at *; omega

theorem dotScale {n} (k : Int) (w : Fin n → Int) (C) :
    dot (fun v => k*w v) C = k*dot w C := by
  unfold dot; induction List.finRange n with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc] at *; rw [ih]

theorem dotOne {n} (C : Fin n → Nat) : dot (fun _ => 1) C = (totalPebbles C : Int) := by
  unfold dot totalPebbles; induction List.finRange n with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.one_mul] at *; rw [ih]

structure Line (n : Nat) where
  w : Fin n → Int
  rhs : Int

def Holds {n} (l : Line n) (C : Fin n → Nat) := dot l.w C ≤ l.rhs

def zero {n} : Line n := ⟨fun _ => 0, 0⟩
def add {n} (a b : Line n) : Line n := ⟨fun v => a.w v + b.w v, a.rhs+b.rhs⟩
def scale {n} (k : Nat) (a : Line n) : Line n := ⟨fun v => (k:Int)*a.w v,(k:Int)*a.rhs⟩

def combine {n} : List (Nat × Line n) → Line n
  | [] => zero
  | (k,a)::xs => add (scale k a) (combine xs)

theorem combineHolds {n} (xs : List (Nat × Line n)) (C) (h : ∀ p ∈ xs, Holds p.2 C) :
    Holds (combine xs) C := by
  induction xs with
  | nil =>
    change dot (fun _ => 0) C ≤ 0
    have z := dotScale 0 (fun (_ : Fin n) => 0) C
    simp at z; omega
  | cons p xs ih =>
    obtain ⟨k,a⟩ := p
    have left := h (k,a) (by simp)
    have right := ih (fun q hq => h q (by simp [hq]))
    change dot (fun v => (k:Int)*a.w v + (combine xs).w v) C ≤ (k:Int)*a.rhs+(combine xs).rhs
    rw [dotAdd,dotScale]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left left (by omega)) right

def budget {n} (a : Line n) (s : Nat) (cap : Fin n → Nat) :=
  a.rhs + dot (fun v => max 0 ((s:Int)-a.w v)) cap

theorem exclude {n} (a : Line n) (s g : Nat) (C cap : Fin n → Nat)
    (ok : Holds a C) (hi : ∀ v, C v ≤ cap v) (mass : g ≤ totalPebbles C)
    (cert : budget a s cap < (s:Int)*g) : False := by
  have pt (v) : (s:Int)*(C v:Int) ≤ a.w v*(C v:Int) + max 0 ((s:Int)-a.w v)*(cap v:Int) := by
    by_cases wh : a.w v ≤ (s:Int)
    · rw [Int.max_eq_right (by omega)]
      have bound := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hi v)) (show 0 ≤ (s:Int)-a.w v by omega)
      rw [Int.sub_mul] at bound; omega
    · rw [Int.max_eq_left (by omega),Int.zero_mul,Int.add_zero]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have sum (xs : List (Fin n)) :
      (xs.map fun v => (s:Int)*(C v:Int)).sum ≤
      (xs.map fun v => a.w v*(C v:Int)).sum + (xs.map fun v => max 0 ((s:Int)-a.w v)*(cap v:Int)).sum := by
    induction xs with
    | nil => simp
    | cons v vs ih => simp only [List.sum_cons,List.map_cons]; have := pt v; omega
  have all := sum (List.finRange n)
  change dot (fun _ => (s:Int)) C ≤ dot a.w C + dot _ cap at all
  have eq := dotScale (s:Int) (fun (_ : Fin n) => 1) C
  simp only [Int.mul_one,dotOne] at eq
  rw [eq] at all
  have le := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr mass) (show 0 ≤ (s:Int) by omega)
  unfold budget at cert; unfold Holds at ok; omega

/-- A nonnegative-slope chord paying for the missing part of a fiber.
The two endpoint tests dominate the two affine pieces of the deficit. -/
theorem deficit (T L H E : Nat) (d a k : Int) (lo : L ≤ E) (hi : E ≤ H)
    (ad : a ≤ d) (nn : 0 ≤ a) (zeroEnd : a*H ≤ k) (leftEnd : d*T-(d-a)*L ≤ k) :
    d*(↑(T-E):Int) + a*E ≤ k := by
  by_cases e : E ≤ T
  · rw [Int.ofNat_sub e,Int.mul_sub]
    have v := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr lo) (show 0 ≤ d-a by omega)
    rw [Int.sub_mul,Int.sub_mul] at v
    rw [Int.sub_mul] at leftEnd; omega
  · have e0 : T-E = 0 := by omega
    simp only [e0,Int.ofNat_zero,Int.mul_zero,Int.zero_add]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) nn) zeroEnd

end GrahamPebbling.Linear
