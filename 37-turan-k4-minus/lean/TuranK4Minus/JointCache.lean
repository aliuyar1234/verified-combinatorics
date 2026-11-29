import TuranK4Minus.MatrixScore
import TuranK4Minus.PackedDot

namespace TuranK4Minus.JointCache
open FlagBound (s s_const)
open PackedDot GramCache

structure Data where
  coefficients : Nat → Nat
  column : Nat → Int
  product : Nat → Int

def Data.coef (c : Data) (i j : Nat) :=
  ScoreTable.signed ((c.coefficients i >>> (60*j)) &&& 0xfffffffffffffff)

def Data.columnOK (c : Data) (d k : Nat) :=
  decide (c.column k = horner base (fun i => c.coef i k) d)

def Data.rowOK (c : Data) (d i : Nat) :=
  decide (c.product i = horner base (fun _ => bias) d +
    s (List.range d) (fun k => c.coef i k * c.column k))

def Data.entry (c : Data) (d i j : Nat) :=
  ((c.product i >>> (144*(d-1-j))) % base) - bias

theorem Data.valid (c : Data) (d : Nat) (hd : d≤388)
    (cc : checkN d (c.columnOK d) = true) (rc : checkN d (c.rowOK d) = true)
    (i j : Nat) (hi : i<d) (hj : j<d) :
    c.entry d i j = s (List.range d) (fun k => c.coef i k*c.coef j k) := by
  have eq : c.entry d i j = digit (c.product i) d j := by
    simp only [Data.entry,digit,Int.shiftRight_eq_div_pow,Int.natCast_pow,Int.pow_mul,base]; rfl
  rw [eq]
  apply PackedDot.correct d c.coef c.column c.product (fun k hk => of_decide_eq_true (checkN_spec cc k hk))
    (fun a ha => of_decide_eq_true (checkN_spec rc a ha)) (2^60) _ _ i j hi hj
  · have h := Nat.mul_le_mul_right (2^60*2^60) hd
    simp only [← Nat.mul_assoc] at h
    exact Int.lt_of_le_of_lt (Int.ofNat_le.mpr h) (by decide)
  · intro u hu k hk
    have bound (x : Nat) : (ScoreTable.signed x).natAbs ≤ x+1 := by
      unfold ScoreTable.signed; split <;> simp <;> omega
    exact Nat.le_trans (bound _) (Nat.succ_le_succ Nat.and_le_right)

structure Checked (d : Nat) where
  data : Data
  entry : ∀ i j, i<d → j<d → data.entry d i j = s (List.range d) (fun k => data.coef i k*data.coef j k)

abbrev Blocks := (t : Nat) → Checked Factors.dimensions[t]!

def inside (t id : Nat) := Factors.starts[t]! ≤ id ∧ id < Factors.starts[t]!+Factors.dimensions[t]!
instance (t id : Nat) : Decidable (inside t id) := inferInstanceAs (Decidable (_ ∧ _))

def gram (blocks : Blocks) (weight : Nat → Nat) : MatrixScore.Gram where
  coef t j a := if inside t a then (blocks t).data.coef (a-Factors.starts[t]!) j else 0
  weight := weight
  dot t a b := if inside t a ∧ inside t b then
    (blocks t).data.entry Factors.dimensions[t]! (a-Factors.starts[t]!) (b-Factors.starts[t]!) else 0
  correct t _ a b := by
    by_cases aa : inside t a <;> by_cases bb : inside t b
    · have ha := aa; have hb := bb
      unfold inside at ha hb
      simpa only [aa,bb,true_and,ite_true] using (blocks t).entry _ _ (by omega) (by omega)
    all_goals simp [aa,bb,s_const]

end TuranK4Minus.JointCache
