import CaccettaHaggkvist.PackedGram6

namespace CaccettaHaggkvist.Canon6
open Density

def intVec (b : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => f 0 + b*intVec b (fun i => f (i+1)) n

private theorem vec_add (b : Int) (f g : Nat → Int) (n) :
    intVec b (fun i => f i+g i) n = intVec b f n+intVec b g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [intVec,ih,Int.mul_add]; omega

private theorem vec_scale (b a : Int) (f : Nat → Int) (n) :
    intVec b (fun i => a*f i) n = a*intVec b f n := by
  induction n generalizing f with
  | zero => simp [intVec]
  | succ n ih => simp only [intVec,ih,Int.mul_add]; ac_rfl

private theorem vec_sum (b : Int) (f : α → Nat → Int) (ks : List α) (n) :
    intVec b (fun i => s ks (fun k => f k i)) n = s ks (fun k => intVec b (f k) n) := by
  induction ks with
  | nil =>
    change intVec b (fun _ => 0) n = 0
    induction n <;> simp_all [intVec]
  | cons k ks ih =>
    change intVec b (fun i => f k i + s ks (fun x => f x i)) n = _
    rw [vec_add,ih]; rfl

private def natVec (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + b*natVec b (fun i => f (i+1)) n

private theorem vec_cast (b : Nat) (f : Nat → Nat) (n) :
    (natVec b f n : Int) = intVec b (fun i => (f i : Int)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [natVec,intVec,Int.natCast_add,Int.natCast_mul,ih]

private theorem vec_congr (b : Int) (f g : Nat → Int) (n)
    (h : ∀ i<n, f i=g i) : intVec b f n = intVec b g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [intVec,h 0 (by omega)]
    rw [ih _ _ (fun i hi => h (i+1) (by omega))]

private theorem vec_digit (b : Nat) (hb : 0<b) (f : Nat → Nat) (n i : Nat) (hi : i<n)
    (hf : ∀ j<n, f j<b) : natVec b f n / b^i % b = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [natVec,Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [Nat.pow_succ,Nat.mul_comm (b^i) b,← Nat.div_div_eq_div_mul]
      simp only [natVec,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h0,Nat.zero_add]
      exact ih _ _ (by omega) (fun j hj => hf (j+1) (by omega))

structure DotTable where
  terms : Nat
  width : Nat
  bits : Nat
  preBound : Nat
  lastBound : Nat
  pre : Nat → Nat → Int
  test : Nat → Nat → Int
  packed : Nat → Nat
  column : Nat → Int

def DotTable.offset (d : DotTable) := d.terms*(d.preBound*d.lastBound)

def DotTable.common (d : DotTable) := decide (2*d.offset < 2^d.bits) &&
  everyNat d.terms (fun k => decide (d.column k =
    intVec (2^d.bits : Nat) (fun v => d.test v k) d.width)) &&
  everyNat d.width (fun v => everyNat d.terms (fun k => decide ((d.test v k).natAbs ≤ d.lastBound)))

def DotTable.rowOK (d : DotTable) (h : Nat) := everyNat d.terms (fun k =>
  decide ((d.pre h k).natAbs ≤ d.preBound)) && decide ((d.packed h : Int) =
    intVec (2^d.bits : Nat) (fun _ => (d.offset : Int)) d.width +
    s (List.range d.terms) (fun k => d.pre h k*d.column k))

def DotTable.atCell (d : DotTable) (h v : Nat) : Int :=
  (((d.packed h >>> (d.bits*v)) % 2^d.bits : Nat) : Int) - d.offset

private theorem sumBound (l : List α) (f : α → Int) (K : Nat)
    (h : ∀ k ∈ l, (f k).natAbs ≤ K) : (s l f).natAbs ≤ l.length*K := by
  induction l with
  | nil => simp [s]
  | cons a l ih =>
    change (f a + s l f).natAbs ≤ (l.length+1)*K
    have ha := h a (by simp)
    have hb := ih (fun k hk => h k (by simp [hk]))
    exact Nat.le_trans (Int.natAbs_add_le ..) (by rw [Nat.add_mul]; omega)

theorem DotTable.cell_eq (d : DotTable) (hc : d.common=true) (h v : Nat) (hv : v<d.width)
    (hr : d.rowOK h=true) : d.atCell h v =
      s (List.range d.terms) (fun k => d.pre h k*d.test v k) := by
  let b := 2^d.bits
  let z (j : Nat) := s (List.range d.terms) (fun k => d.pre h k*d.test j k)
  let digit (j : Nat) := ((d.offset : Int)+z j).toNat
  simp only [DotTable.common,Bool.and_eq_true,decide_eq_true_eq] at hc
  simp only [DotTable.rowOK,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hb : 2*d.offset<b := hc.1.1
  have absBound (j) (hj : j<d.width) : (z j).natAbs ≤ d.offset := by
    have := sumBound (List.range d.terms) (fun k => d.pre h k*d.test j k)
        (d.preBound*d.lastBound) (fun k hk => by
      have ha := of_decide_eq_true (everyNat_spec hr.1 k (List.mem_range.mp hk))
      have ht := of_decide_eq_true (everyNat_spec (everyNat_spec hc.2 j hj) k (List.mem_range.mp hk))
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha ht)
    simpa [z,DotTable.offset] using this
  have castD (j) (hj : j<d.width) : (digit j : Int)=d.offset+z j := by
    have := absBound j hj; dsimp [digit]; omega
  have hval : d.packed h = natVec b digit d.width := by
    apply Int.ofNat_inj.mp
    rw [vec_cast,vec_congr _ _ (fun j => (d.offset:Int)+z j) _ castD,vec_add]
    unfold z
    rw [vec_sum]
    rw [hr.2]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left; intro k hk
    rw [vec_scale,← of_decide_eq_true (everyNat_spec hc.1.2 k (List.mem_range.mp hk))]
  have get := vec_digit b (by omega) digit d.width v hv (fun j hj => by
    have := absBound j hj; have := castD j hj; omega)
  unfold DotTable.atCell
  rw [hval,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^d.bits=b by rfl,get]
  change (digit v : Int) - d.offset = z v
  rw [castD v hv]
  omega

end CaccettaHaggkvist.Canon6
