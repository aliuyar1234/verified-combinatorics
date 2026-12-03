import ErdosNesetril.Defs
import Std

namespace ErdosNesetril.Solution
open FinGraph

/-- The rooted ternary tree through depth three, numbered in breadth-first order. -/
def ternaryTree : FinGraph 40 where
  adj u v := decide ((u.val > 0 ∧ (u.val-1)/3 = v.val) ∨
                     (v.val > 0 ∧ (v.val-1)/3 = u.val))
  loopless := by decide
  symm := by decide

theorem ternaryTree_degree : ternaryTree.MaxDegAtMost 4 ∧ ternaryTree.degree 0 = 3 := by
  unfold MaxDegAtMost
  decide

/-- The 36 edges left after deleting the three edges at the root. -/
def branchEdge (i : Fin 36) : Fin 40 × Fin 40 :=
  (⟨4+i.val, by omega⟩, ⟨(3+i.val)/3, by omega⟩)

private def rootTip (i : Fin 3) : Fin 40 := ⟨1+i.val, by omega⟩

/-- Nine distinct colors on the middle level, then the same nine new colors on each arm. -/
def branchColor (i : Fin 36) : Fin 20 :=
  ⟨if i.val < 9 then i.val else 9+i.val%9, by split <;> omega⟩

theorem branchEdges_cover : ∀ x y : Fin 40, ternaryTree.adj x y = true → x ≠ 0 → y ≠ 0 →
    ∃ i, SameUnorderedEdge x y (branchEdge i).1 (branchEdge i).2 := by
  intro x y h hx hy
  simp only [ternaryTree,decide_eq_true_eq] at h
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · refine ⟨⟨x.val-4,by omega⟩,Or.inl ⟨?_,?_⟩⟩ <;> apply Fin.ext <;> simp [branchEdge] <;> omega
  · refine ⟨⟨y.val-4,by omega⟩,Or.inr ⟨?_,?_⟩⟩ <;> apply Fin.ext <;> simp [branchEdge] <;> omega

theorem branchColor_valid :
    (∀ i, ternaryTree.adj (branchEdge i).1 (branchEdge i).2 = true) ∧
    (∀ i j, i ≠ j →
      ternaryTree.EdgesConflict (branchEdge i).1 (branchEdge i).2 (branchEdge j).1 (branchEdge j).2 →
      branchColor i ≠ branchColor j) := by
  unfold EdgesConflict
  decide

private theorem blocked : ∀ (i : Fin 3) (t : Fin 18), ∃ j : Fin 36,
    (branchColor j).val = t.val ∧
    ¬SameUnorderedEdge 0 (rootTip i) (branchEdge j).1 (branchEdge j).2 ∧
    ternaryTree.EdgesConflict 0 (rootTip i) (branchEdge j).1 (branchEdge j).2 := by
  unfold SameUnorderedEdge EdgesConflict
  decide

/-- This particular strong partial coloring cannot extend with its existing colors fixed. -/
theorem branchColor_no_extension : ¬ ∃ c : Fin 40 → Fin 40 → Fin 20,
    (∀ i, c (branchEdge i).1 (branchEdge i).2 = branchColor i) ∧
    (∀ u v x y, ternaryTree.adj u v = true → ternaryTree.adj x y = true →
      ¬SameUnorderedEdge u v x y → ternaryTree.EdgesConflict u v x y → c u v ≠ c x y) := by
  rintro ⟨c,hfix,hc⟩
  have tips : ∀ i, ternaryTree.adj 0 (rootTip i) = true := by decide
  have large (i : Fin 3) : 18 ≤ (c 0 (rootTip i)).val := by
    apply Classical.byContradiction
    intro h
    obtain ⟨j,eq,hd,hr⟩ := blocked i ⟨(c 0 (rootTip i)).val,by omega⟩
    have ne := hc _ _ _ _ (tips i) (branchColor_valid.1 j) hd hr
    rw [hfix] at ne
    exact ne (Fin.ext eq.symm)
  have distinct (i j : Fin 3) (hne : i ≠ j) : c 0 (rootTip i) ≠ c 0 (rootTip j) := by
    apply hc _ _ _ _ (tips i) (tips j) ?_ (Or.inl (Or.inl rfl))
    unfold SameUnorderedEdge rootTip
    grind
  have h₀ := large 0
  have h₁ := large 1
  have h₂ := large 2
  have hn := distinct 0 1 (by decide)
  have hm := distinct 1 2 (by decide)
  have hl := distinct 0 2 (by decide)
  omega

end ErdosNesetril.Solution
