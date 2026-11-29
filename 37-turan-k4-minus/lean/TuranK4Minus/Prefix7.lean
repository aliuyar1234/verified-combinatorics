import TuranK4Minus.ImageGraph
import TuranK4Minus.DotScore

namespace TuranK4Minus.Prefix7
open Canon7
open GramRecord (flagMask)

private theorem filtered (l : List Nat) (f : Nat → Bool) :
    ((l.map fun j => if f j then 1 <<< j else 0).sum) = EdgeBits.code (l.filter f) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases ha : f a <;> simp [ha,EdgeBits.code] at * <;> exact ih

theorem sum_bits (m count : Nat) :
    ((List.range count).map (fun j => if m.testBit j then 1 <<< j else 0)).sum = m % 2^count := by
  rw [filtered]
  apply Nat.eq_of_testBit_eq; intro j
  rw [EdgeBits.member_bit _ (List.nodup_range.filter _),Nat.testBit_mod_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.mem_filter,List.mem_range,Bool.and_eq_true]

def Slots (n : Nat) [NeZero n] (v : Fin n → Fin 7) (count : Nat) : Prop :=
  ∀ j : Fin count,
    let a := v (Fin.ofNat n (Orbit.a j)); let b := v (Fin.ofNat n (Orbit.b j))
    let c := v (Fin.ofNat n (Orbit.c j))
    ¬(a=b ∨ b=c ∨ a=c) ∧ index a b c = j.val

theorem mask_slots (n count : Nat) [NeZero n] (v : Fin n → Fin 7) (valid : Slots n v count) (m : Nat) :
    flagMask n count ((graph m).pullback v) = m % 2^count := by
  rw [← sum_bits]
  unfold flagMask
  apply congrArg List.sum; apply List.map_congr_left; intro j hj
  obtain ⟨nd,idx⟩ := valid ⟨j,List.mem_range.mp hj⟩
  have he : ((graph m).pullback v).edge (Fin.ofNat n (Orbit.a j)) (Fin.ofNat n (Orbit.b j))
      (Fin.ofNat n (Orbit.c j)) = m.testBit j := by
    change (if _ then false else _) = _
    rw [ite_eq_right nd,idx]
  rw [he]

def lhs4 := #v[(0:Fin 7),1,2,3]
def rhs4 := #v[(0:Fin 7),4,5,6]
def lhs5 := #v[(0:Fin 7),1,2,3,4]
def rhs5 := #v[(0:Fin 7),1,2,5,6]
def lhs6 := #v[(0:Fin 7),1,2,3,4,5]
def rhs6 := #v[(0:Fin 7),1,2,3,4,6]

private theorem s4 : Slots 4 lhs4.get 4 := by unfold Slots; decide +kernel
private theorem s5 : Slots 5 lhs5.get 10 := by unfold Slots; decide +kernel
private theorem s6 : Slots 6 lhs6.get 20 := by unfold Slots; decide +kernel

private theorem right (n count : Nat) [NeZero n] (v w : Fin n → Fin 7) (p : Fin 5040)
    (eq : ∀ a, vertex p (v a) = w a) (val : Slots n w count) (m : Nat) :
    flagMask n count ((graph m).pullback v) = Orbit.image p m % 2^count := by
  have he : ((graph m).pullback v) = (graph (Orbit.image p m)).pullback w := by
    have pull := ImageGraph.pull_image p m
    rw [← pull]; apply ImageGraph.graph_ext; funext a b c
    change (graph _).edge (vertex p (v a)) (vertex p (v b)) (vertex p (v c)) = _
    simp only [eq,Hypergraph3.pullback]
  rw [he,mask_slots _ _ _ val]

theorem keys (k : Layout7.Kind) (m : Nat) :
    DotScore.keys k (graph m) Orders.labels = match k with
      | .one => (Factors.flag1 (m%16),Factors.flag1 (Orbit.image 450 m%16))
      | .three => (Factors.flag3 (m%1024),Factors.flag3 (Orbit.image 16 m%1024))
      | .five => (Factors.flag5 (m%1048576),Factors.flag5 (Orbit.image 1 m%1048576)) := by
  cases k
  · change (Factors.flag1 (flagMask 4 4 ((graph m).pullback lhs4.get)),Factors.flag1 (flagMask 4 4 ((graph m).pullback rhs4.get))) = _
    rw [mask_slots _ _ _ s4,right 4 4 rhs4.get lhs4.get 450 (by decide +kernel) s4]; rfl
  · change (Factors.flag3 (flagMask 5 10 ((graph m).pullback lhs5.get)),Factors.flag3 (flagMask 5 10 ((graph m).pullback rhs5.get))) = _
    rw [mask_slots _ _ _ s5,right 5 10 rhs5.get lhs5.get 16 (by decide +kernel) s5]; rfl
  · change (Factors.flag5 (flagMask 6 20 ((graph m).pullback lhs6.get)),Factors.flag5 (flagMask 6 20 ((graph m).pullback rhs6.get))) = _
    rw [mask_slots _ _ _ s6,right 6 20 rhs6.get lhs6.get 1 (by decide +kernel) s6]; rfl

end TuranK4Minus.Prefix7
