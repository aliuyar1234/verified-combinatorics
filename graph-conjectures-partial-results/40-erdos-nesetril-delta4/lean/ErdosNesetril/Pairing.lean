import ErdosNesetril.Factors
import ErdosNesetril.Components
import ErdosNesetril.Covers
import Std

namespace ErdosNesetril.Solution
open FinGraph

set_option maxRecDepth 4096

-- Three doubled six-cycles. Reroute the matching edge 0--2 in each copy
-- to vertex 2 of the next copy. Four denotes absence of a directed edge.
private def forwardLabel (a b : Fin 36) : Nat :=
  let c := a.val/12
  let j := a.val%12/2
  if a.val%12 = 0 ∧ b.val%12 = 2 then
    if b.val/12 = (c+1)%3 then 0 else 4
  else if c = b.val/12 ∧ (j+1)%6 = b.val%12/2 then
    if j%2 = 0 then (if a.val%2 = b.val%2 then 0 else 1+c)
    else 1 + ((c + (if a.val%2 = b.val%2 then 1 else 2))%3)
  else 4

/-- Values 0 through 3 name the four perfect matchings. -/
def switchedLabel (a b : Fin 36) := min (forwardLabel a b) (forwardLabel b a)

def switchedC6 : FinGraph 36 where
  adj a b := decide (switchedLabel a b < 4)
  loopless := by decide
  symm := by decide

theorem switchedC6_matchings : ∀ (i : Fin 4) (v : Fin 36),
    ((List.finRange 36).filter (fun w => switchedLabel v w == i.val)).length = 1 := by decide

theorem switchedC6_regular : ∀ v, switchedC6.degree v = 4 := by decide

theorem switchedC6_bipartite : switchedC6.IsBipartite :=
  ⟨fun v => v.val/2%2 == 0,by decide⟩

private def distanceToZero (v : Fin 36) : Nat := (#[0,2,3,1,2,2,3,3,2,2,1,1,4,2,1,3,2,2,3,3,4,4,3,3,4,6,5,5,6,6,7,7,6,6,5,5] : Array Nat)[v.val]!

theorem switchedC6_connected : ∀ x y, SameComponent switchedC6 x y := by
  intro x y s closed
  have down : ∀ v : Fin 36, v ≠ 0 → ∃ u, switchedC6.adj v u = true ∧
      distanceToZero u < distanceToZero v := by decide
  have all (v : Fin 36) : s v = s 0 := by
    induction h : distanceToZero v using Nat.strongRecOn generalizing v with
    | ind t ih =>
      by_cases zero : v = 0
      · simp [zero]
      obtain ⟨u,edge,lt⟩ := down v zero
      exact (closed _ _ edge).trans (ih _ (h ▸ lt) _ rfl)
  exact (all x).trans (all y).symm

/-- Pair matching 0 with matching i+1, or take the complementary pair. -/
def matchingPair (i : Fin 3) (first : Bool) : FinGraph 36 where
  adj a b := switchedC6.adj a b &&
    (((switchedLabel a b == 0 || switchedLabel a b == i.val+1)) == first)
  loopless := by intro v; simp [switchedC6.loopless]
  symm := by intro a b; simp [switchedC6.symm a b,switchedLabel,Nat.min_comm (forwardLabel a b)]

theorem matchingPair_partition : ∀ i a b,
    switchedC6.adj a b = ((matchingPair i true).adj a b || (matchingPair i false).adj a b) ∧
    ¬((matchingPair i true).adj a b = true ∧ (matchingPair i false).adj a b = true) := by
  intro i a b
  simp only [matchingPair]
  cases switchedC6.adj a b <;> cases (switchedLabel a b == 0 || switchedLabel a b == i.val+1) <;> decide

theorem matchingPair_regular : ∀ i p v, (matchingPair i p).degree v = 2 := by decide

private def witnessEdge (copy : Fin 3) (odd : Nat) (i : Nat) : Fin 36 × Fin 36 :=
  let j := (2*(i/4)+odd)%6
  (⟨12*copy.val+2*j+i%4/2,by omega⟩,
   ⟨12*copy.val+2*((j+1)%6)+i%2,by omega⟩)

private theorem factorClique {G H : FinGraph n} (f : Fin t → Fin n × Fin n)
    (present : ∀ i, H.adj (f i).1 (f i).2 = true)
    (distinct : ∀ i j, i ≠ j → ¬SameUnorderedEdge (f i).1 (f i).2 (f j).1 (f j).2)
    (conflict : ∀ i j, G.EdgesConflict (f i).1 (f i).2 (f j).1 (f j).2)
    (h : FactorColoring G H k) : t ≤ k := by
  obtain ⟨c,_,hp⟩ := h
  let g := fun i => c (f i).1 (f i).2
  have diff {i j} (ne : i ≠ j) : g i ≠ g j :=
    hp _ _ _ _ (present i) (present j) (distinct i j ne) (conflict i j)
  have nd : ((List.finRange t).map g).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne => diff ne))
  have sub : (List.finRange t).map g ⊆ List.finRange k := fun x _ => List.mem_finRange x
  simpa using nd.length_le_of_subset sub

/-- Every pairing of the specified matching decomposition needs at least 11 plus 10 colors. -/
theorem matchingPair_lower (i : Fin 3) (h : FactorColoring switchedC6 (matchingPair i true) k)
    (lcolor : FactorColoring switchedC6 (matchingPair i false) l) : 11 ≤ k ∧ 10 ≤ l := by
  constructor
  · apply factorClique (fun j : Fin 11 => witnessEdge i 0 (j.val+1)) _ _ _ h
    · clear h lcolor; revert i; decide
    · unfold SameUnorderedEdge; clear h lcolor; revert i; decide
    · unfold EdgesConflict; clear h lcolor; revert i; decide
  · apply factorClique (fun j : Fin 10 =>
      witnessEdge i 1 (if j.val < 8 then j.val else 2*j.val-7)) _ _ _ lcolor
    · clear h lcolor; revert i; decide
    · unfold SameUnorderedEdge; clear h lcolor; revert i; decide
    · unfold EdgesConflict; clear h lcolor; revert i; decide

theorem switchedC6_upper : switchedC6.HasStrongEdgeColoring 12 := by
  let f := fun v : Fin 36 => (⟨v.val%12,by omega⟩ : Fin 12)
  apply color_pullback f _ _ blowupC6_upper
  · decide +revert
  · decide +revert

end ErdosNesetril.Solution
