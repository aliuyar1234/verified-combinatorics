import TuranK4Minus.DegreeRecord
import TuranK4Minus.PackedDot

namespace TuranK4Minus.GramCache
open FlagBound (s)
open PackedDot

def checkN (n : Nat) (f : Nat → Bool) := (List.range n).all f

theorem checkN_spec {n f} (h : checkN n f = true) (i) (hi : i<n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

def coefficient (t i j : Nat) := DegreeRecord.value t j (Factors.starts[t]!+i)

private theorem signed_bound (x : Nat) : (ScoreTable.signed x).natAbs ≤ x+1 := by
  unfold ScoreTable.signed; split <;> simp <;> omega

private theorem coef_bound (t i j : Nat) : (coefficient t i j).natAbs ≤ 2^60 := by
  have mask_bound (x mask : Nat) : (ScoreTable.signed (x &&& mask)).natAbs ≤ mask+1 :=
    Nat.le_trans (signed_bound _) (Nat.succ_le_succ Nat.and_le_right)
  have old (a : Nat) : (GramRecord.value t j a).natAbs ≤ 536870912 := by
    unfold GramRecord.value
    split
    · exact mask_bound _ _
    · decide
  unfold coefficient DegreeRecord.value
  split
  · split
    · rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (old _)) (by decide)
    · exact mask_bound _ _
  · decide

structure Table (t : Nat) where
  column : Nat → Int
  packed : Nat → Int

def columnOK (t : Nat) (tab : Table t) (k : Nat) :=
  decide (tab.column k = horner base (fun i => coefficient t i k) Factors.dimensions[t]!)

def rowOK (t : Nat) (tab : Table t) (i : Nat) :=
  let d := Factors.dimensions[t]!
  decide (tab.packed i = horner base (fun _ => bias) d +
    s (List.range d) (fun k => coefficient t i k * tab.column k))

theorem sound (t : Nat) (tab : Table t) (small : Factors.dimensions[t]! ≤ 388)
    (cols : ∀ k, k<Factors.dimensions[t]! → columnOK t tab k = true)
    (rows : ∀ i, i<Factors.dimensions[t]! → rowOK t tab i = true) (i j : Nat)
    (hi : i<Factors.dimensions[t]!) (hj : j<Factors.dimensions[t]!) :
    digit (tab.packed i) Factors.dimensions[t]! j =
      s (List.range Factors.dimensions[t]!) (fun k => coefficient t i k * coefficient t j k) := by
  apply correct _ _ tab.column tab.packed (fun k hk => of_decide_eq_true (cols k hk))
    (fun u hu => of_decide_eq_true (rows u hu)) (2^60)
  · have h := Nat.mul_le_mul_right (2^60*2^60) small
    simp only [← Nat.mul_assoc] at h
    have b : ((388*(2^60:Nat)*2^60 : Nat) : Int) < bias := by decide
    exact Int.lt_of_le_of_lt (Int.ofNat_le.mpr h) b
  · exact fun u _ k _ => coef_bound t u k
  · exact hi
  · exact hj

end TuranK4Minus.GramCache
