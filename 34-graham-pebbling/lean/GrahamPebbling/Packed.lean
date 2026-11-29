import GrahamPebbling.FiberBox

namespace GrahamPebbling.Packed
open Linear FiberBox

/-- Radix for an exact positional representation of all 64 coefficients. -/
abbrev radix : Int := 340282366920938463463374607431768211456

def digits {n} (w : Fin n → Int) : List (Fin n) → Int
  | [] => 0
  | v::xs => w v + radix * digits w xs

def enc {n} (w : Fin n → Int) := digits w (List.finRange n)

theorem digitsAdd {n} (a b : Fin n → Int) (xs) :
    digits (fun i => a i + b i) xs = digits a xs + digits b xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [digits,ih,Int.mul_add]; omega

theorem digitsScale {n} (k : Int) (a : Fin n → Int) (xs) :
    digits (fun i => k*a i) xs = k*digits a xs := by
  induction xs with
  | nil => simp [digits]
  | cons v vs ih => simp only [digits,ih,Int.mul_add]; rw [Int.mul_left_comm radix k]

/-- An exact encoding, a bound for each signed digit, and the right-hand side. -/
structure Sig where
  value : Int
  norm : Nat
  rhs : Int

def Describes {n} (s : Sig) (l : Line n) := s.value = enc l.w ∧
    (∀ v, -(s.norm:Int) ≤ l.w v ∧ l.w v ≤ s.norm) ∧ s.rhs = l.rhs

def Sig.plus (a b : Sig) : Sig := ⟨a.value+b.value,a.norm+b.norm,a.rhs+b.rhs⟩
def Sig.times (k : Nat) (a : Sig) : Sig := ⟨(k:Int)*a.value,k*a.norm,(k:Int)*a.rhs⟩

theorem plusOK {n} {l h : Line n} {a b} (x : Describes a l) (y : Describes b h) :
    Describes (a.plus b) (add l h) := by
  obtain ⟨xe,xb,xr⟩ := x; obtain ⟨ye,yb,yr⟩ := y
  refine ⟨?_,?_,by simp [Sig.plus,add,xr,yr]⟩
  · simp [Sig.plus,add,enc,digitsAdd,xe,ye,enc]
  · intro v; have := xb v; have := yb v; simp only [Sig.plus,add,Int.natCast_add]; omega

theorem timesOK {n} (k : Nat) {l : Line n} {a} (x : Describes a l) :
    Describes (a.times k) (scale k l) := by
  obtain ⟨eq,b,r⟩ := x
  refine ⟨?_,?_,by simp [Sig.times,scale,r]⟩
  · simp [Sig.times,scale,enc,digitsScale,eq,enc]
  · intro v
    have lo := Int.mul_le_mul_of_nonneg_left (b v).1 (show 0 ≤ (k:Int) by omega)
    have hi := Int.mul_le_mul_of_nonneg_left (b v).2 (show 0 ≤ (k:Int) by omega)
    simpa [Sig.times,scale,Int.mul_neg] using And.intro lo hi

def errorDigits {n} (d : Nat) (bound : Nat) (cap : Fin n → Nat) :
    List (Fin n) → Int → Int
  | [],_ => 0
  | v::xs,p => max 0 ((d:Int) - (p % radix - bound))*(cap v:Int) +
      errorDigits d bound cap xs (p / radix)

theorem errorEq {n} (d b : Nat) (cap : Fin n → Nat) (w : Fin n → Int)
    (small : 2*(b:Int) < radix) (bounds : ∀ v, -(b:Int) ≤ w v ∧ w v ≤ b) (xs : List (Fin n)) :
    errorDigits d b cap xs (digits (fun v => w v + b) xs) =
      (xs.map (fun v => max 0 ((d:Int)-w v)*(cap v:Int))).sum := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    let tail := digits (fun v => w v + b) vs
    have h := bounds v
    have hv : 0 ≤ w v + b ∧ w v + b < radix := by omega
    have rem : (w v + b + radix*tail) % radix = w v + b := by unfold radix at *; omega
    have quo : (w v + b + radix*tail) / radix = tail := by unfold radix at *; omega
    change max 0 ((d:Int)-((w v + b + radix*tail) % radix - b))*(cap v:Int) +
      errorDigits d b cap vs ((w v + b + radix*tail) / radix) = _
    rw [rem,quo,Int.add_sub_cancel,ih]; rfl

def fastBudget {n} (d : Nat) (s : Sig) (cap : Fin n → Nat) (ones : Int) :=
  s.rhs + errorDigits d s.norm cap (List.finRange n) (s.value + (s.norm:Int)*ones)

theorem budgetOK {n} (d : Nat) {s : Sig} {l : Line n} (matchS : Describes s l)
    (cap : Fin n → Nat) (small : 2*(s.norm:Int) < radix) {ones : Int}
    (oneEq : ones = enc (fun (_ : Fin n) => 1)) : fastBudget d s cap ones = budget l d cap := by
  obtain ⟨eq,b,r⟩ := matchS
  have shift := digitsAdd l.w (fun _ => (s.norm:Int)) (List.finRange n)
  have onesVal := digitsScale (s.norm:Int) (fun _ : Fin n => (1:Int)) (List.finRange n)
  simp only [Int.mul_one] at onesVal
  unfold fastBudget budget dot; rw [eq,r,oneEq]; unfold enc
  rw [← onesVal,← shift,errorEq d _ cap l.w small b]

end GrahamPebbling.Packed
