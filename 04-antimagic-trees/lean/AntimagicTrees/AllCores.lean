import AntimagicTrees.PrimaryShapes
import AntimagicTrees.PackingCertificates

namespace AntimagicTrees

/-- The full catalog packing lemma, allowing a switched gadget at large orders. -/
theorem catalog_packings {q : Nat} (hq : 27 ≤ q) (odd : q%2=1) (sh : GadgetShape) :
    ∃ alt ts, packsCatalog q sh alt ts := by
  by_cases hi : q ≤ 301
  · obtain ⟨ts,ok⟩ := finite_primary_packings q hq hi odd (primaryShape sh)
    exact ⟨false,ts,primary_packs_catalog hq ok⟩
  · exact large_catalog_packings q (by omega) odd sh

/-- Prescribed singleton labels, their zero-sum parent cores and a maximum residual
    packing for every feasible order, with the single reduced-capacity order-eleven row. -/
theorem nonadjacent_core_packing {q : Nat} (odd : q%2=1) (sh : GadgetShape)
    (fits : 2*pairBudget sh+1 ≤ q) :
    corePacking q sh (if q=11 ∧ sh=.twoPairs then 0 else ((q-1)/2-pairBudget sh)/3) := by
  by_cases hi : q ≤ 25
  · exact small_core_packing q odd hi sh fits
  · have hq : 27 ≤ q := by omega
    obtain ⟨alt,ts,h⟩ := catalog_packings hq odd sh
    simpa [show q ≠ 11 by omega] using catalog_to_core_packing hq h

end AntimagicTrees
