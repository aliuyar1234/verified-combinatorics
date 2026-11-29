import TuranK4Minus.RouteFacts
import TuranK4Minus.DotLookup

set_option exponentiation.threshold 4096
namespace TuranK4Minus.RouteEval
open FlagBound Orders Layout7 DotScore Components RouteFacts Canon7 Group7 DegreeRecord Contracted

def idOf : Kind → Nat → Nat
  | .one => Factors.flag1 | .three => Factors.flag3 | .five => Factors.flag5

def prefixMask : Kind → Nat
  | .one => 15 | .three => 1023 | .five => 1048575

private theorem first (k : Kind) (m : Nat) : (keys k (graph m) labels).1 = idOf k (m &&& prefixMask k) := by
  rw [Prefix7.keys]
  cases k
  · simpa only [prefixMask,idOf] using congrArg Factors.flag1 (Nat.and_two_pow_sub_one_eq_mod m 4).symm
  · simpa only [prefixMask,idOf] using congrArg Factors.flag3 (Nat.and_two_pow_sub_one_eq_mod m 10).symm
  · simpa only [prefixMask,idOf] using congrArg Factors.flag5 (Nat.and_two_pow_sub_one_eq_mod m 20).symm

private theorem swapped (k : Kind) (G : Hypergraph3 7) (l : Layout) :
    (keys k G (swapTails k l)).1 = (keys k G l).2 := by
  match l with
  | [_,_,_,_,_,_,_] => cases k <;> rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

private theorem oriented_keys (k : Kind) (l : Layout) (m : Nat) (p : Fin 5040)
    (eq : l.map (vertex p) = labels) :
    (keys k (graph m) l).1 = idOf k (Orbit.image p m &&& prefixMask k) := by
  have he := keys_map k (graph (Orbit.image p m)) (vertex p) l
  rw [ImageGraph.pull_image,eq] at he
  rw [he,first]

private theorem edge_normal (m : Nat) :
    edgeTerm (p*10^30) (q*10^30) (graph m) labels =
      (if m.testBit 0 then ((q*10^30 : Nat) : Int) else 0) - (p*10^30 : Nat) := rfl

private theorem edge_map (G : Hypergraph3 7) (v : Fin 7 → Fin 7) (l : Layout) :
    edgeTerm (p*10^30) (q*10^30) (G.pullback v) l = edgeTerm (p*10^30) (q*10^30) G (l.map v) := by
  match l with
  | [_,_,_,_,_,_,_] | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

def degCode (a : Nat) : Int :=
  (q*10^15 : Nat) * degreeValue (a &&& 1023) *
  ((if a.testBit 30 then 1 else 0) - (if a.testBit 31 then 1 else 0))

private theorem deg_normal (m : Nat) :
    degree.onList (graph m) labels = degCode (m &&& needA .degree) := by
  have pref := Prefix7.mask_slots 5 10 Prefix7.lhs5.get (by unfold Prefix7.Slots; decide +kernel) m
  change (q*10^15 : Nat) * degreeValue (GramRecord.flagMask 5 10 ((graph m).pullback Prefix7.lhs5.get)) *
    ((if m.testBit 30 then (1:Int) else 0) - (if m.testBit 31 then 1 else 0)) = _
  rw [pref]
  unfold degCode
  have lo : needA .degree &&& 1023 = 1023 := by decide
  have b30 : (needA .degree).testBit 30 = true := by decide
  have b31 : (needA .degree).testBit 31 = true := by decide
  have prefix_eq : m &&& 1023 = m%1024 := Nat.and_two_pow_sub_one_eq_mod m 10
  simp only [Nat.and_assoc,lo,Nat.testBit_and,b30,b31,Bool.and_true,prefix_eq]

def numeric (lut : Lookup) (k : Part) (a b : Nat) : Int :=
  match k with
  | .degree => degCode a
  | .one => matrix lut .one (Factors.flag1 a,Factors.flag1 b)
  | .three => matrix lut .three (Factors.flag3 a,Factors.flag3 b) +
      ((if a.testBit 0 then ((q*10^30 : Nat) : Int) else 0) - (p*10^30 : Nat))
  | .five => matrix lut .five (Factors.flag5 a,Factors.flag5 b)

def imageAt (k : Part) (m : Nat) (e : Entry) :=
  numeric packedLookup k (Orbit.image e.2.1 m &&& needA k) (Orbit.image e.2.2 m &&& needB k)

theorem at_eq (k : Part) (m : Nat) (e : Entry) (ok : refTest k e = true) :
    feature packedLookup k (graph m) e.1 = imageAt k m e := by
  simp only [refTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,hp⟩,hs⟩,_⟩,_⟩ := ok
  have a := oriented_keys k.kind e.1 m (asPerm e.2.1) h₁
  have b := oriented_keys k.kind (swapTails k.kind e.1) m (asPerm e.2.2) h₂
  rw [swapped] at b
  simp only [asPerm,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hs] at a b
  have pair : keys k.kind (graph m) e.1 =
      (idOf k.kind (Orbit.image e.2.1 m &&& prefixMask k.kind),
       idOf k.kind (Orbit.image e.2.2 m &&& prefixMask k.kind)) := Prod.ext a b
  cases k with
  | one | five => simp only [Part.kind] at pair; simp only [feature,imageAt,numeric,pair,idOf,prefixMask,needA,needB]
  | three =>
    have he := edge_map (graph (Orbit.image e.2.1 m)) (vertex (asPerm e.2.1)) e.1
    have hh := ImageGraph.pull_image (asPerm e.2.1) m
    simp only [asPerm,Nat.mod_eq_of_lt hp] at hh he h₁
    rw [hh,h₁,edge_normal] at he
    simp only [Part.kind] at pair
    simp only [feature,pair,imageAt,numeric,idOf,prefixMask,needA,needB,he,Nat.testBit_and,
      show Nat.testBit 1023 0 = true by decide,Bool.and_true]
  | degree =>
    have he := Sampling.deg_map degree (graph (Orbit.image e.2.1 m)) (vertex (asPerm e.2.1)) e.1
    have hh := ImageGraph.pull_image (asPerm e.2.1) m
    simp only [asPerm,Nat.mod_eq_of_lt hp] at hh he h₁
    rw [hh,h₁,deg_normal] at he
    exact he

def primitive (k : Part) (exp : Nat) (e : Entry) : Int :=
  numeric packedLookup k
    (((exp*Orbit.kernels e.2.1) >>> 1394) &&& needA k)
    (((exp*Orbit.kernels e.2.2) >>> 1394) &&& needB k)

private theorem primitive_eq (k : Part) (m : Nat) (e : Entry) (h : refTest k e = true) :
    primitive k (ImageGraph.expandedMask m) e = imageAt k m e := by
  simp only [refTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hp := h.1.1.1.2
  have hs := h.1.1.2
  have a := ImageGraph.packed_image (asPerm e.2.1) m
  have b := ImageGraph.packed_image (asPerm e.2.2) m
  simp only [asPerm,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hs,PackedPermutation.middle,
    PackedPermutation.place,PackedPermutation.radix] at a b
  unfold primitive imageAt
  rw [← a,← b,← Nat.and_two_pow_sub_one_eq_mod,← Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  simp only [Nat.and_assoc]
  cases k <;> rfl

def evaluate (k : Part) (exp : Nat) := s (refs k.kind) (primitive k exp)

private theorem masked (k : Part) (m : Nat) (e : Entry) (ok : refTest k e = true) :
    imageAt k (m &&& keep k) e = imageAt k m e := by
  simp only [refTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  let p : Fin 5040 := ⟨e.2.1,ok.1.1.1.2⟩
  let t : Fin 5040 := ⟨e.2.2,ok.1.1.2⟩
  unfold imageAt
  rw [ImageGraph.image_and p,ImageGraph.image_and t,Nat.and_assoc,Nat.and_assoc,ok.1.2,ok.2]

theorem evaluate_correct (k : Part) (m : Nat) :
    walk (feature packedLookup k (graph m)) (parts k.kind labels) =
    evaluate k (ImageGraph.expandedMask (m &&& keep k)) := by
  rw [← walk_eq,← GramRecord.sum_perm (reference k.kind)]
  unfold evaluate
  simp only [s,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro e he
  have ok := List.all_eq_true.mp (refs_ok k) e he
  rw [at_eq k m e ok,primitive_eq k _ e ok,masked k m e ok]

end TuranK4Minus.RouteEval
