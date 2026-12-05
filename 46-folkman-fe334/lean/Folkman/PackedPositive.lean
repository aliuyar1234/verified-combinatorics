import Folkman.PackedLanes
import Folkman.Triangular

namespace Folkman.Solution.PackedPositive
open Gram PackedLanes

def mask (w n s : Nat) := marker (2^w) (2^(w-1)) n s

def above (w n s : Nat) (v e : Int) : Bool :=
  let m := mask w n s
  let z := (v + ((2^(w-1) : Nat) + e) * (ones (2^w) n : Nat)).toNat
  m &&& z == m

def pivotValue (w n j : Nat) (v : Int) : Int :=
  let h := 2^(w-1)
  (digit (2^w) (v + (h * ones (2^w) n : Nat)).toNat j : Int) - h

def rowOK (w n i : Nat) (v e p : Int) : Bool :=
  above w n (i+1) v e && above w n (i+1) (-v) e && decide (p ≤ pivotValue w n i v)

/-- The two sign masks bound every coefficient strictly above the pivot.
The pivot is extracted from the same packed product. -/
theorem row_sound (w n i : Nat) (f : Nat → Int) (v e p : Int)
    (hw : 1 < 2^w) (hh : 2^(w-1) < 2^w) (he : 0 ≤ e)
    (hi : i < n) (eq : pack (2^w : Nat) n f = v)
    (size : ∀ j < n, let h : Int := (2^(w-1) : Nat);
                      -(h-e) ≤ f j ∧ f j < (2^w : Nat) - h - e ∧
                      f j ≤ h-e ∧ -f j < (2^w : Nat) - h - e)
    (check : rowOK w n i v e p = true) :
    p ≤ f i ∧ ∀ j < n, i < j → -e ≤ f j ∧ f j ≤ e := by
  obtain ⟨⟨lo,up⟩,pivot⟩ := (by simpa only [rowOK,Bool.and_eq_true,decide_eq_true_eq] using check :
    (above w n (i+1) v e = true ∧ above w n (i+1) (-v) e = true) ∧ p ≤ pivotValue w n i v)
  have get := digit_pack (2^w) n hw (fun j => f j + (2^(w-1) : Nat)) (by
    intro j hj; have h := size j hj; dsimp only at h; omega) i hi
  rw [pack_add,pack_const _ _ hw,eq] at get
  have piv : pivotValue w n i v = f i := by
    unfold pivotValue; dsimp only; rw [Int.natCast_mul]; omega
  refine ⟨piv ▸ pivot,?_⟩
  intro j hj ij
  have h₁ := lower_lanes w n (i+1) f e hw _ hh (by
    intro k hk; have h := size k hk; dsimp only at h; omega) (by
    dsimp only; rw [eq]; exact beq_iff_eq.mp lo) j (by omega) hj
  have nEq : pack (2^w : Nat) n (fun k => -f k) = -v := by
    have h := pack_mul (2^w : Nat) n (-1) f
    rw [eq] at h; simpa only [Int.neg_one_mul] using h
  have h₂ := lower_lanes w n (i+1) (fun k => -f k) e hw _ hh (by
    intro k hk; have h := size k hk; dsimp only at h; omega) (by
    dsimp only; rw [nEq]; exact beq_iff_eq.mp up) j (by omega) hj
  exact ⟨h₁,by omega⟩

def biased (w n bias : Nat) (v : Int) : Nat := (v + (bias*ones (2^w) n : Nat)).toNat

def value (w n bias : Nat) (v : Int) (j : Nat) : Int :=
  (digit (2^w) (biased w n bias v) j : Int) - bias

def factorOK (w n bias d i : Nat) (v : Int) : Bool :=
  let b := 2^w
  let z := biased w n bias v
  decide (0 ≤ v+(bias*ones b n : Nat)) && decide (z < b^n) &&
    (z &&& ((2*bias-1)*ones b n) == z) && (z % b^i == bias*ones b i) &&
    (digit b z i == bias+d)

private theorem digit_mod (b z i j : Nat) (hj : j < i) : digit b (z%b^i) j = digit b z j := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
  have pow : b^i = (b^j*b) * b^k := by rw [hk,Nat.pow_add,Nat.pow_succ]
  unfold digit; rw [pow]
  have h (x : Nat) : x / b^j % b = (x % (b^j*b))/b^j := (Nat.mod_mul_right_div_self x (b^j) b).symm
  rw [h,h z,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

theorem factor_sound (w n bias d i : Nat) (v : Int) (hw : 1 < 2^w)
    (hb : 0 < bias) (lim : 2*bias ≤ 2^w) (ok : factorOK w n bias d i v = true) :
    pack (2^w : Nat) n (value w n bias v) = v ∧ value w n bias v i = d ∧
    (∀ j < i, value w n bias v j = 0) ∧
    ∀ j < n, -(bias : Int) ≤ value w n bias v j ∧ value w n bias v j ≤ bias := by
  simp only [factorOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨pos,limZ⟩,maskOk⟩,front⟩,diag⟩ := ok
  have hval : ∀ j < n, digit (2^w) (biased w n bias v) j ≤ 2*bias-1 := by
    intro j hj
    have t := digit_le_of_mask w _ _ j maskOk
    rw [const_digit _ _ _ _ hw (by omega) hj] at t
    exact t
  refine ⟨?_,?_,?_,?_⟩
  · unfold value; rw [biased_row _ _ _ _ hw limZ]; unfold biased; omega
  · unfold value; rw [diag,Int.natCast_add]; omega
  · intro j hj
    unfold value; rw [← digit_mod _ _ _ j hj,front,const_digit _ _ _ _ hw (by omega) hj]; omega
  · intro j hj; have := hval j hj; unfold value; omega

end Folkman.Solution.PackedPositive
