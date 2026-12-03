import WoodallConjecture.Defs
import Std

namespace WoodallConjecture.ArcList

abbrev Edge (n : Nat) := Fin n × Fin n

def listed {n} (L : List (Edge n)) : FinMultiDigraph n L.length :=
  ⟨fun i => L[i.val].1, fun i => L[i.val].2⟩

theorem index_of_mem {α} {L : List α} {a} (h : a ∈ L) :
    ∃ i : Fin L.length, L[i.val] = a := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨j, hj⟩, he⟩

def leaves {n} (S : Fin n → Bool) (e : Edge n) := S e.1 && !S e.2

theorem listed_size {n} (L : List (Edge n)) (S) :
    (listed L).dicutSize S = L.countP (leaves S) := by
  have h : (List.finRange L.length).map (fun i => L[i.val]) = L := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  conv => rhs; rw [← h, List.countP_map]
  simp [List.countP_eq_length_filter, FinMultiDigraph.dicutSize, listed, leaves, Function.comp_def]

end WoodallConjecture.ArcList
