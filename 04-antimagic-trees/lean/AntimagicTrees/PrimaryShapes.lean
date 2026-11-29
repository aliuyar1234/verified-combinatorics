import AntimagicTrees.SmallCores

namespace AntimagicTrees

def primaryShape : GadgetShape → ResidualShape
  | .twoPairs => .fromThree
  | .threePairs => .fromFour
  | .oppositeTriples | .commonOdd => .fromFive
  | .mixed => .twoAndFromSeven

private theorem size_primary (k : Nat) (sh : GadgetShape) :
    (((List.range (6+k)).map (·+1)).filter (primaryShape sh).contains).length =
    6+k-(excluded sh false).length := by
  induction k with
  | zero => cases sh <;> decide
  | succ k ih =>
    rw [show 6+(k+1) = (6+k)+1 by omega, List.range_succ, List.map_append,
      List.filter_append, List.length_append, ih]
    have yes : (primaryShape sh).contains (6+k+1) = true := by
      cases sh <;> simp [primaryShape,ResidualShape.contains] <;> omega
    have maxH : (excluded sh false).length ≤ 6 := by cases sh <;> decide
    simp [yes]
    omega

theorem primary_packs_catalog {q : Nat} {sh : GadgetShape} {ts : List IndexTriple}
    (hq : 27 ≤ q) (pack : maximumPacking q (primaryShape sh) ts) : packsCatalog q sh false ts := by
  obtain ⟨size,nd,ok⟩ := pack
  have eq : (q-1)/2 = 6+((q-1)/2-6) := by omega
  have card : (groundIndices q (primaryShape sh)).length = (q-1)/2-(excluded sh false).length := by
    unfold groundIndices
    rw [eq]
    exact size_primary _ sh
  rw [card] at size
  refine ⟨size,nd,?_⟩
  intro p hp
  have h := List.all_eq_true.mp ok p hp
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1,fun x hx => ?_⟩
  have c := List.all_eq_true.mp h.2 x hx
  cases sh <;> simp [primaryShape,ResidualShape.contains,excluded] at c ⊢ <;> omega

theorem catalog_to_core_packing {q : Nat} (hq : 27 ≤ q) {sh : GadgetShape} {alt : Bool}
    {ts : List IndexTriple} (h : packsCatalog q sh alt ts) :
    corePacking q sh (((q-1)/2 - pairBudget sh)/3) := by
  have len : (excluded sh alt).length = pairBudget sh := by cases sh <;> cases alt <;> rfl
  refine ⟨catalogCore q sh alt, ts, catalogCore_valid q hq sh alt, h.1.trans (by rw [len]), h.2.1,?_⟩
  intro p hp
  obtain ⟨ha,hex⟩ := h.2.2 p hp
  refine ⟨ha,fun x hx => ?_⟩
  obtain ⟨i,j,k⟩ := p
  simp [tripleIndices] at hx
  simp [admissible] at ha
  have absPos : 0 < x := by omega
  have absMax : 2*x < q := by omega
  have ne := hex x (by simp [tripleIndices]; exact hx)
  have equiv := catalogCore_indices q hq sh alt x absPos absMax
  exact ⟨fun hm => ne (equiv.mp (.inl hm)), fun hm => ne (equiv.mp (.inr hm))⟩

end AntimagicTrees
