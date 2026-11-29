import TreePacking.DiameterGate
import TreePacking.Certificates.Trees15

namespace TreePacking.Catalog.Data

abbrev DiamGate (k : Nat) (ids : List Nat) (i : Nat) :=
  i ∈ ids ∨ ∃ w, DiameterGate.farTest k (trees15 k)[i]! w = true

theorem diamGateBlock {k lo len} (ids : List Nat) (ws : Array Nat)
    (ok : allBelow (fun d => ids.contains (lo+d) ||
      DiameterGate.farTest k (trees15 k)[lo+d]! ws[d]!) len = true) :
    Segment (DiamGate k ids) lo len := by
  intro i
  have h := allBelow_spec ok i.isLt
  simp only [Bool.or_eq_true] at h
  rcases h with h|h
  · exact Or.inl (List.contains_iff_mem.mp h)
  · exact Or.inr ⟨_,h⟩

theorem diamId {k} {g : FinGraph k} {ids} (i : Fin (trees15 k).size)
    (cp : Nonempty (Copy g (bitEdge (trees15 k)[i]))) (diam : g.DiamAtMost 4) (h : DiamGate k ids i) :
    i.val ∈ ids := by
  rcases h with h|⟨w,hw⟩
  · exact h
  · obtain ⟨c⟩ := cp
    rw [getElem!_pos (trees15 k) i.val i.isLt] at hw
    exact False.elim (DiameterGate.excludes c hw diam)

end TreePacking.Catalog.Data
