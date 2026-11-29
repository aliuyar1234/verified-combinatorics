import TreePacking.Certificates.ThreeLeaf15
import TreePacking.Certificates.DiameterFour15

namespace TreePacking.Catalog.Data

/-- Catalogue-index predicate for the union of all three order-15 tables. -/
def accepted15 (i j : Nat) : Bool :=
  supports15 i j || (spiderIds15.contains i && spiderIds13.contains j) ||
    (diamIds15.contains i && diamIds13.contains j)

theorem acceptedPair {T : Family 15} (I : Input T trees15)
    (h : accepted15 (I.id 15) (I.id 13)=true) : PacksIntoKn T := by
  simp only [accepted15,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at h
  rcases h with (main|⟨a,b⟩)|⟨a,b⟩
  · exact order15Pair I main
  · exact spiderIdsPack I a b
  · exact diamIdsPack I a b

end TreePacking.Catalog.Data
