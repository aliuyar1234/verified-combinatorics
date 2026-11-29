import CaccettaHaggkvist.ProductEvidence6
import CaccettaHaggkvist.ProductStemChecked6
import CaccettaHaggkvist.BatchScore6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem prodCongr₂ (f : α → β → γ) {a b : α} {x y : β} (h : a=b) (e : x=y) : f a x=f b y := by cases h; cases e; rfl
private theorem lastChecked : everyNat 243 (fun v =>
  decide (v%3=pack ((unpack 5 v).take 1)) &&
  decide (v%9=pack ((unpack 5 v).take 2)) &&
  decide (v%27=pack ((unpack 5 v).take 3)) &&
  decide (v%81=pack ((unpack 5 v).take 4))) = true := by decide +kernel
theorem productKeys_matrix (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
    let g := make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    fastProductKeys (left5Key (slot g)) (lastKey (slot g)) = productScore g := by
  let u : List E := [x0,x1,x2,x3,x5,x6,x7,x9,x10,x12]
  let w : List E := [x4,x8,x11,x13,x14]
  change fastProductKeys (pack u) (pack w) = _
  have hv : pack w<243 := by
    rw [← (show (3:Nat)^5=243 by decide)]
    exact pack_lt w
  obtain ⟨f1,f2,f3,f4⟩ := stemOnWords x0 x1 x2 x3 x5 x6 x7 x9 x10 x12
  have hw : unpack 5 (pack w) = w := unpack_pack w
  have lv := everyNat_spec lastChecked _ hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, hw, and_assoc] at lv
  obtain ⟨l1,l2,l3,l4⟩ := lv
  unfold fastProductKeys productScore
  dsimp only
  have ht1 : productType1 u < 1 := by
    rw [← (show (3:Nat)^0=1 by decide)]
    exact pack_lt []
  have hh1 : productPrefix1 u < 729 := by
    rw [← (show (3:Nat)^6=729 by decide)]
    exact pack_lt [prodEdge u 0,prodEdge u 1,prodEdge u 2,prodEdge u 3,prodEdge u 4,prodEdge u 9]
  have a1 : prodField1 (productStem (pack u)) / 729 = productType1 u := by
    rw [f1,Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hh1,Nat.zero_add]
  have b1 : prodField1 (productStem (pack u)) % 729 = productPrefix1 u := by
    rw [f1,Nat.mul_add_mod_of_lt hh1]
  rw [a1, b1, productLookup1_spec _ _ _ ht1 hh1 (Nat.mod_lt _ (by decide)), l1]
  have ht2 : productType2 u < 3 := by
    rw [← (show (3:Nat)^1=3 by decide)]
    exact pack_lt [prodEdge u 0]
  have hh2 : productPrefix2 u < 729 := by
    rw [← (show (3:Nat)^6=729 by decide)]
    exact pack_lt [prodEdge u 1,prodEdge u 4,prodEdge u 2,prodEdge u 5,prodEdge u 3,prodEdge u 6]
  have a2 : prodField2 (productStem (pack u)) / 729 = productType2 u := by
    rw [f2,Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hh2,Nat.zero_add]
  have b2 : prodField2 (productStem (pack u)) % 729 = productPrefix2 u := by
    rw [f2,Nat.mul_add_mod_of_lt hh2]
  rw [a2, b2, productLookup2_spec _ _ _ ht2 hh2 (Nat.mod_lt _ (by decide)), l2]
  have ht3 : productType3 u < 27 := by
    rw [← (show (3:Nat)^3=27 by decide)]
    exact pack_lt [prodEdge u 0,prodEdge u 1,prodEdge u 4]
  have hh3 : productPrefix3 u < 729 := by
    rw [← (show (3:Nat)^6=729 by decide)]
    exact pack_lt [prodEdge u 2,prodEdge u 5,prodEdge u 7,prodEdge u 3,prodEdge u 6,prodEdge u 8]
  have a3 : prodField3 (productStem (pack u)) / 729 = productType3 u := by
    rw [f3,Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hh3,Nat.zero_add]
  have b3 : prodField3 (productStem (pack u)) % 729 = productPrefix3 u := by
    rw [f3,Nat.mul_add_mod_of_lt hh3]
  rw [a3, b3, productLookup3_spec _ _ _ ht3 hh3 (Nat.mod_lt _ (by decide)), l3]
  have ht4 : productType4 u < 729 := by
    rw [← (show (3:Nat)^6=729 by decide)]
    exact pack_lt [prodEdge u 0,prodEdge u 1,prodEdge u 2,prodEdge u 4,prodEdge u 5,prodEdge u 7]
  have hh4 : productPrefix4 u < 81 := by
    rw [← (show (3:Nat)^4=81 by decide)]
    exact pack_lt [prodEdge u 3,prodEdge u 6,prodEdge u 8,prodEdge u 9]
  have a4 : prodField4 (productStem (pack u)) / 81 = productType4 u := by
    rw [f4,Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hh4,Nat.zero_add]
  have b4 : prodField4 (productStem (pack u)) % 81 = productPrefix4 u := by
    rw [f4,Nat.mul_add_mod_of_lt hh4]
  rw [a4, b4, productLookup4_spec _ _ _ ht4 hh4 (Nat.mod_lt _ (by decide)), l4]
  exact (prodCongr₂ (·+·) (prodCongr₂ (·+·) (prodCongr₂ (·+·) (pattern1_eq prodFamily1 prodP prodQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (pattern2_eq prodFamily2 prodP prodQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)) (pattern3_eq prodFamily3 prodP prodQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)) (pattern4_eq prodFamily4 prodP prodQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14))

end CaccettaHaggkvist.Canon6
