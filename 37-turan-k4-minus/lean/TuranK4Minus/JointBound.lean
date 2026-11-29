import TuranK4Minus.CurvatureRows
import TuranK4Minus.SubsetRows

namespace TuranK4Minus.WeightedTransfer
open FlagBound Orders Weighted Sampling

def Correction.add (a b : Correction) : Correction where
  term H l := a.term H l+b.term H l
  natural H v l := by rw [a.natural,b.natural]

theorem Correction.add_valid (a b : Correction) (ha : a.Valid p q A) (hb : b.Valid p q B) :
    (a.add b).Valid p q (fun n => A n+B n) := by
  intro n H v M hf proper hw best gap
  have left := ha H v M hf proper hw best gap
  have right := hb H v M hf proper hw best gap
  change _ ≤ listTotal _ (fun l => a.term H l+b.term H l)
  have add (xs : List (Fin n)) : listTotal xs (fun l => a.term H l+b.term H l) =
      listTotal xs (a.term H)+listTotal xs (b.term H) := by simp only [listTotal,total,s_add]
  rw [add]
  simp only [Int.natCast_add,Int.neg_add,Int.add_mul]
  exact Int.add_le_add left right

def signed (r : DegreeRow) : Correction where
  term := r.onList
  natural := fun H u l => deg_map r H u l

theorem signed_valid (r : DegreeRow) : (signed r).Valid p q (fun _ => 2*r.limit) := by
  intro n H v M _ _ hw best _
  have le := degree_error r H v hw best
  change _ ≤ total _ (r.term H)
  simpa only [Int.natCast_mul,Int.cast_ofNat_Int,Int.neg_mul] using le

theorem all_orders (p q : Nat) (rows : List (Nat × Row)) (r : Correction)
    (cost : Nat → Nat) (valid : r.Valid p q cost)
    (finite : ∀ G : Hypergraph3 7, G.K4MinusFree →
      s (arrangements 7 labels) (fun l => raw p q rows G l+r.term G l) ≤ 0) :
    Target_Turan_K4Minus p q :=
  target_of_weighted (all_weights p q rows r cost valid finite)

end TuranK4Minus.WeightedTransfer
