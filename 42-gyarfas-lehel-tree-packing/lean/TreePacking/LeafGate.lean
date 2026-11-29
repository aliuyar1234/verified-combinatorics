import TreePacking.Paths
import TreePacking.Certificate

namespace TreePacking.LeafGate
open Catalog

/-- The low four digits name distinct vertices; the next four name their
    possible neighbours. -/
def fourTest (k m w : Nat) : Bool :=
  allBelow (fun i => decide (digit w i < k) &&
    allBelow (fun j => decide (digit w j < digit w i)) i &&
    allBelow (fun x => !bitEdge m (digit w i) x || (x == digit w (i+4))) k) 4

theorem excludes {k m w} {g : FinGraph k} (large : 1 < k) (ht : g.IsTree)
    (cp : Copy g (bitEdge m)) (test : fourTest k m w = true) : 4 ≤ g.leafCount := by
  let labels := (List.finRange k).map cp.label
  have dup : labels.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange k).imp (fun ne eq => ne (cp.inj _ _ eq)))
  have all (v : Fin k) : v ∈ labels := Catalog.cover dup
    (t:=List.finRange k) (by intro x _; exact List.mem_finRange _) (by simp [labels]) (List.mem_finRange v)
  have onto v : ∃ u, cp.label u=v := by
    obtain ⟨u,_,h⟩ := List.mem_map.mp (all v)
    exact ⟨u,h⟩
  have atI (i : Fin 4) := Bool.and_eq_true_iff.mp (allBelow_spec test i.isLt)
  let dest (i : Fin 4) : Fin k := ⟨digit w i,of_decide_eq_true (Bool.and_eq_true_iff.mp (atI i).1).1⟩
  let f (i : Fin 4) := (onto (dest i)).choose
  have eqf (i : Fin 4) : cp.label (f i)=dest i := (onto (dest i)).choose_spec
  have strict (i j : Fin 4) (h : i<j) : (dest i).val < (dest j).val :=
    of_decide_eq_true (allBelow_spec (Bool.and_eq_true_iff.mp (atI j).1).2 h)
  have inj (i j : Fin 4) (eq : f i=f j) : i=j := by
    have same := (eqf i).symm.trans ((congrArg cp.label eq).trans (eqf j))
    by_cases h : i<j
    · have := strict _ _ h; omega
    by_cases h' : j<i
    · have := strict _ _ h'; omega
    omega
  have isLeaf (i : Fin 4) : g.degree (f i)=1 := by
    let neighbors := (List.finRange k).filter (g.adj (f i))
    let images := neighbors.map (fun u => (cp.label u).val)
    have nodup : images.Nodup := List.pairwise_map.mpr
      (((List.nodup_finRange k).filter _).imp (fun ne eq => ne (cp.inj _ _ (Fin.ext eq))))
    have le := nodup.length_le_of_subset (l₂ := [digit w (i+4)]) (by
      intro x hx; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      have edge := cp.edge _ _ (List.mem_filter.mp hu).2
      rw [eqf] at edge
      have check := allBelow_spec (atI i).2 (cp.label u).isLt
      change bitEdge m (digit w i) (cp.label u) = true at edge
      simpa [edge] using check)
    have pos := Paths.degreePositive ht large (f i)
    have bound : g.degree (f i) ≤ 1 := by simpa [images,neighbors,FinGraph.degree] using le
    omega
  have d : ((List.finRange 4).map f).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 4).imp (fun ne h => ne (inj _ _ h)))
  have h := d.length_le_of_subset (l₂ := (List.finRange k).filter (fun v => g.degree v == 1))
    (by intro x hx; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx; simp [isLeaf,List.mem_finRange])
  simpa [FinGraph.leafCount] using h

end TreePacking.LeafGate
