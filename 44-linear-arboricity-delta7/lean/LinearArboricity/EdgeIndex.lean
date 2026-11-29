import LinearArboricity.Defs

namespace LinearArboricity.Solution.EdgeIndex
def pairs (n : Nat) := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v)
abbrev Edge (n : Nat) := Fin (pairs n).length
def ends {n} (e : Edge n) := (pairs n)[e.val]
def sorted {n} (a b : Fin n) := if a.val ≤ b.val then (a,b) else (b,a)
def edge {n} (a b : Fin n) : Edge n :=
  ⟨(pairs n).idxOf (sorted a b),List.idxOf_lt_length_of_mem (by simp [pairs,sorted]; split <;> simp)⟩
theorem ends_edge {n} (a b : Fin n) : ends (edge a b) = (sorted a b) :=
  List.getElem_idxOf _
theorem edge_sym {n} (a b : Fin n) : edge a b = edge b a := by
  have h : sorted a b = sorted b a := by unfold sorted; split <;> split <;> grind
  apply Fin.ext; simp only [edge,h]
theorem ends_cases {n} (a b : Fin n) :
    ends (edge a b) = (a,b) ∨ ends (edge a b) = (b,a) := by
  rw [ends_edge]; unfold sorted; split <;> simp


end LinearArboricity.Solution.EdgeIndex
