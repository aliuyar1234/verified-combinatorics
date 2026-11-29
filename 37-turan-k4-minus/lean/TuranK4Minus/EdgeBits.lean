namespace TuranK4Minus.EdgeBits

private theorem set_unoccupied (v i : Nat) (clear : v.testBit i = false) :
    2^i + v = 2^i ||| v := by
  let d := 2^i
  have hd : d > 0 := Nat.two_pow_pos _
  have e : v/d % 2 = 0 := by
    have h := Nat.mod_lt (v/d) (by decide : 0<2)
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at clear
    change ¬ v/d % 2 = 1 at clear
    omega
  let k := v/d/2
  let r := v%d
  have hk : 2*k = v/d := by
    have hh := Nat.mod_add_div (v/d) 2
    simpa [k,e] using hh
  have hr : r < d := Nat.mod_lt _ hd
  have hv : v = 2^(i+1)*k+r := by
    rw [Nat.pow_succ,Nat.mul_assoc,hk,Nat.add_comm]
    exact (Nat.mod_add_div v d).symm
  have hr' : r < 2^(i+1) := by rw [Nat.pow_succ]; change r<d*2; omega
  have hs : d+r < 2^(i+1) := by rw [Nat.pow_succ]; change d+r<d*2; omega
  have hlow : d+r = d ||| r := by simpa [d] using Nat.two_pow_add_eq_or_of_lt hr 1
  calc 2^i + v = 2^(i+1)*k+(d+r) := by change d+v = _; rw [hv]; ac_rfl
       _ = (2^(i+1)*k) ||| (d+r) := Nat.two_pow_add_eq_or_of_lt hs _
       _ = d ||| ((2^(i+1)*k) ||| r) := by rw [hlow]; ac_rfl
       _ = 2^i ||| v := by rw [← Nat.two_pow_add_eq_or_of_lt hr', ← hv]

def code (xs : List Nat) := ((xs.map fun i => 1 <<< i).sum)

theorem member_bit (xs : List Nat) (h : xs.Nodup) (i : Nat) :
    (code xs).testBit i = decide (i ∈ xs) := by
  induction xs generalizing i with
  | nil => simp [code]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp h
    have hh : (code xs).testBit a = false := by simpa [ha] using ih hx a
    change ((1 <<< a) + code xs).testBit i = _
    rw [Nat.shiftLeft_eq,Nat.one_mul,set_unoccupied _ _ hh,Nat.testBit_or,Nat.testBit_two_pow,ih hx]
    simp [eq_comm]
end TuranK4Minus.EdgeBits
