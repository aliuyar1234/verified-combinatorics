import TuranK4Minus.SixEval
import TuranK4Minus.Prefix7
import TuranK4Minus.RouteFacts

set_option exponentiation.threshold 4096
namespace TuranK4Minus.SixPolynomial
open FlagBound Orders Canon7 Variations WeightedTransfer CurvatureRecord SixEval
open JointData.Roots (q D)

def refOK (e : Ref) :=
  let u := (vec e).get
  decide (e.2<5040) &&
  (e.1 == [u 0,u 1,u 2,u 3,u 4,u 5,6]) &&
  decide (∀ j, (u j).val < 6 ∧ vertex (RouteFacts.asPerm e.2) (u j) = Prefix7.lhs6.get j) &&
  (Orbit.image e.2 1048575 == 1048575)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem refs_valid : JointData.Orders.refs.all refOK = true := by decide +kernel

def bitValue (m k : Nat) : Int := if m.testBit (20+k) then 1 else 0

private theorem edge_sum (m : Nat) (a b : Fin 7) (ha : a.val<6) (hb : b.val<6) :
    Codegree.edge (graph m) a b 6 =
    s (List.range 15) (fun j => bitValue m j * Codegree.edge (graph (1 <<< (20+j))) a b 6) := by
  by_cases dup : a=b
  · subst b
    simp [Codegree.edge,Hypergraph3.irrefl _ a a 6 (Or.inl rfl),s_const]
  have ne1 : a≠6 := fun h => by subst a; contradiction
  have ne2 : b≠6 := fun h => by subst b; contradiction
  have valid : ¬(a=b ∨ b=6 ∨ a=6) := by simp [dup,ne1,ne2]
  have range : ∀ x y : Fin 7, x.val<6 → y.val<6 → x≠y →
      20≤index x y 6 ∧ index x y 6<35 := by decide +kernel
  let k := index a b 6 - 20
  have bounds := range a b ha hb dup
  have idx : 20+k = index a b 6 := by dsimp [k]; omega
  have single (j : Nat) : Codegree.edge (graph (1 <<< (20+j))) a b 6 = if j=k then 1 else 0 := by
    simp only [Codegree.edge,graph,valid,ite_false,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    by_cases h : j=k
    · simp [h,idx]
    · have off : 20+j ≠ index a b 6 := by omega
      simp [h,off,Ne.symm off]
  have pick (j) : bitValue m j*(if j=k then (1:Int) else 0) =
      (if j=k then bitValue m j else 0) := by split <;> simp_all
  simp only [single,pick]
  rw [Variations.select _ _ _ List.nodup_range,ite_eq_left (List.mem_range.mpr (by dsimp [k]; omega))]
  simp only [Codegree.edge,graph,valid,ite_false,bitValue,idx]

private theorem expansion (m : Nat) (e : Ref) (small : ∀ j, ((vec e).get j).val<6) (d : Direction) :
    Move.energy (graph m) (vec e).get d.distribution 6 =
    s (List.range 15) (fun j => bitValue m j * basis d e j) := by
  let u := (vec e).get
  let L := d.distribution
  let K := List.range 15
  let F (a b : Fin 6 × Int) (j : Nat) :=
    bitValue m j*(a.2*b.2*Codegree.edge (graph (1 <<< (20+j))) (u a.1) (u b.1) 6)
  have entry (a b : Fin 6 × Int) :
      a.2*b.2*Codegree.edge (graph m) (u a.1) (u b.1) 6 = s K (F a b) := by
    rw [edge_sum _ _ _ (small _) (small _),← s_mul]
    apply congrArg List.sum; apply List.map_congr_left; intro j _
    dsimp [F]; ac_rfl
  have outer (j) : bitValue m j*basis d e j = s L (fun a => s L (fun b => F a b j)) := by
    simp only [basis,Move.energy,← s_mul,L,F,u]
  change s L (fun a => s L (fun b => a.2*b.2*Codegree.edge (graph m) (u a.1) (u b.1) 6)) = s K _
  simp only [entry,outer]
  rw [s_comm K L]
  congr 1; funext a; rw [s_comm]

private theorem mask_eq (m : Nat) (e : Ref) (h : refOK e = true) :
    GramRecord.flagMask 6 20 ((graph m).pullback (vec e).get) = rootMask (m &&& 1048575) e := by
  simp only [refOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let t : Fin 5040 := ⟨e.2,h.1.1.1⟩
  have eq : RouteFacts.asPerm e.2=t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  have img : (graph m).pullback (vec e).get = (graph (Orbit.image e.2 m)).pullback Prefix7.lhs6.get := by
    have hv := ImageGraph.pull_image t m
    rw [← hv]; apply ImageGraph.graph_ext; funext a b c
    change (graph _).edge (vertex t _) (vertex t _) (vertex t _) = _
    have mp (j) : vertex t ((vec e).get j) = Prefix7.lhs6.get j := eq ▸ (h.1.2 j).2
    rw [mp,mp,mp]; rfl
  rw [img,Prefix7.mask_slots 6 20 _ (by unfold Prefix7.Slots; decide +kernel)]
  have packed := ImageGraph.packed_image t (m &&& 1048575)
  change PackedPermutation.middle (_*_) = Orbit.image e.2 (m &&& 1048575) at packed
  have bits := ImageGraph.image_and t m 1048575
  change Orbit.image e.2 (m &&& 1048575) = Orbit.image e.2 m &&& Orbit.image e.2 1048575 at bits
  rw [h.2] at bits
  have same := packed.trans bits
  unfold PackedPermutation.middle PackedPermutation.place PackedPermutation.radix at same
  unfold rootMask
  rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have low := congrArg (· &&& 1048575) same
  rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc] at low
  simpa only [show (2^41-1) &&& 1048575 = 1048575 by decide,Nat.and_assoc,Nat.and_self] using low.symm

theorem term_eq (m : Nat) (e : Ref) (h : refOK e = true) :
    root6.term (graph m) e.1 = s (List.range 15) (fun j =>
      bitValue m j*lane e (rootMask (m &&& 1048575) e) j) := by
  have pref := mask_eq m e h
  simp only [refOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let root := rootMask (m &&& 1048575) e
  let u := (vec e).get
  have small (j) := (h.1.2 j).1
  have row (d : Direction) : (curve d).correction.term (graph m) e.1 =
      -((q*D*curvAt d.slot root : Nat) : Int) * s (List.range 15) (fun j => bitValue m j*basis d e j) := by
    rw [h.1.1.2]
    change -((q*D*curvAt d.slot (GramRecord.flagMask 6 20 ((graph m).pullback (vec e).get)) : Nat) : Int) *
      Move.energy (graph m) (vec e).get d.distribution 6 = _
    rw [pref,expansion _ _ small]
  change (curve .first).correction.term _ _ + (curve .second).correction.term _ _ +
    (curve .third).correction.term _ _ = _
  rw [row,row,row]
  have lin (z : Int) (f : Nat → Int) : s (List.range 15) (fun j => bitValue m j*(z*f j)) =
      z*s (List.range 15) (fun j => bitValue m j*f j) := by
    rw [← s_mul]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ac_rfl
  simp only [lane,Int.mul_add,s_add,lin,Direction.slot,root]

end TuranK4Minus.SixPolynomial
