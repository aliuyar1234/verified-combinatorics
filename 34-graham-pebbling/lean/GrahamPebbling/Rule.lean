import GrahamPebbling.Linear
import GrahamPebbling.FiberTransfer

namespace GrahamPebbling.Linear

def spike {n} (s : Fin n) (v : Fin n) : Int := if v=s then 1 else 0

theorem dotSpike {n} (s : Fin n) (C : Fin n → Nat) : dot (spike s) C = C s := by
  have e : (fun v => spike s v * (C v : Int)) = (fun v => (pile s (C s) v : Int)) := by
    funext v; by_cases k : v=s <;> simp [spike,pile,k]
  unfold dot; rw [e]
  have sum (xs : List (Fin n)) : (xs.map fun v => (pile s (C s) v : Int)).sum =
      ((xs.map (pile s (C s))).sum : Nat) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [sum]; exact congrArg Int.ofNat (Fiber.sumHit _ _)

structure Term (m : Nat) where
  feature : Fin m
  price : Nat
  demand : Nat
  slope : Nat
  intercept : Nat

def short {n m} (fs : Fin m → Fin n → Nat) (C : Fin n → Nat) (t : Term m) :=
  t.price * (t.demand - score (fs t.feature) C)

def termLine {n m} (fs : Fin m → Fin n → Nat) (t : Term m) : Line n :=
  ⟨fun v => ((t.price*t.slope*fs t.feature v : Nat) : Int),(t.price*t.intercept : Nat)⟩

def validEnds {m} (lo hi : Fin m → Nat) (d : Nat) (t : Term m) : Bool := decide
  (t.slope ≤ d ∧ t.slope*hi t.feature ≤ t.intercept ∧
    d*t.demand ≤ t.intercept + (d-t.slope)*lo t.feature)

private theorem termBound {n m} (fs : Fin m → Fin n → Nat) (C : Fin n → Nat)
    {lo hi : Fin m → Nat} {d} (t : Term m) (ends : validEnds lo hi d t = true)
    (low : lo t.feature ≤ score (fs t.feature) C) (high : score (fs t.feature) C ≤ hi t.feature) :
    (d:Int) * (short fs C t : Int) + dot (termLine fs t).w C ≤ (termLine fs t).rhs := by
  obtain ⟨ad,z,l⟩ := of_decide_eq_true ends
  have left : (d:Int)*t.demand - ((d:Int)-t.slope)*lo t.feature ≤ t.intercept := by
    have K := Int.ofNat_le.mpr l
    simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub ad] at K; omega
  have h := deficit _ _ _ _ (d:Int) (t.slope:Int) t.intercept low high
    (Int.ofNat_le.mpr ad) (by omega) (Int.ofNat_le.mpr z) left
  have result := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (t.price:Int) by omega)
  have eq := dotScale ((t.price:Int)*t.slope) (fun v => (fs t.feature v:Int)) C
  simp only [dotNat] at eq
  unfold termLine short; simp only [Int.natCast_mul]
  rw [eq]; simp only [Int.mul_add] at result
  simpa only [Int.mul_assoc,Int.mul_left_comm] using result

def costLine {n m} (fs : Fin m → Fin n → Nat) (s : Fin n) (d : Nat) :
    List (Term m) → Line n
  | [] => ⟨fun v => (d:Int)* spike s v,-(d:Int)⟩
  | t::ts => add (termLine fs t) (costLine fs s d ts)

theorem costValid {n m} (fs : Fin m → Fin n → Nat) (C : Fin n → Nat)
    (s : Fin n) (d : Nat) (ts : List (Term m)) (lo hi : Fin m → Nat)
    (low : ∀ i, lo i ≤ score (fs i) C) (high : ∀ i, score (fs i) C ≤ hi i)
    (ends : ts.all (validEnds lo hi d) = true)
    (game : C s < (ts.map (short fs C)).sum) : Holds (costLine fs s d ts) C := by
  have all (ls : List (Term m)) (ok : ls.all (validEnds lo hi d) = true) :
      (d:Int)*((ls.map (short fs C)).sum:Int) + dot (costLine fs s d ls).w C ≤
        (costLine fs s d ls).rhs + (d:Int)*((C s:Int)+1) := by
    induction ls with
    | nil => simp [costLine,dotScale,dotSpike,Int.mul_add]; omega
    | cons t xs ih =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      have p := termBound fs C t one (low _) (high _)
      have q := ih rest
      simp only [Int.mul_add,Int.mul_one] at q
      simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add,costLine,add,dotAdd]
      omega
  have less : (C s:Int)+1 ≤ ((ts.map (short fs C)).sum:Int) := by omega
  have mul := Int.mul_le_mul_of_nonneg_left less (show 0 ≤ (d:Int) by omega)
  have result := all ts ends
  unfold Holds; omega

end GrahamPebbling.Linear
