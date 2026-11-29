import GracefulTrees.DoubleHub

namespace GracefulTrees

/-- The sole remaining numbered-tree case is the degree-three triple. -/
theorem five_leaf_iff_three_hubs :
    Target_FiveLeafTrees ↔ ∀ n (T : FinTree n), T.branchDegrees=[3,3,3] → IsGraceful T := by
  have count {n} (T : FinTree n) : T.branchDegrees.length≤n := by
    have b := List.length_filter_le (fun v => decide (3≤T.deg v)) (List.finRange n)
    simpa [FinTree.branchDegrees] using b
  constructor
  · intro all n T triple
    have b := count T; simp [triple] at b
    have h := T.leaves_eq_excess (by omega); simp [triple] at h
    exact all n (by omega) T (by omega)
  · intro triple n hn T bound
    by_cases small : T.leafCount≤4
    · exact four_leaf_trees _ hn _ small
    by_cases tiny : n<2
    · apply five_leg_spiders n hn T _ bound
      have b := count T
      simpa [FinTree.IsSpider,FinTree.branchDegrees] using (show T.branchDegrees.length≤1 by omega)
    have hs := T.five_leaf_branch_degrees (by omega) bound
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    have h := T.leaves_eq_excess (by omega)
    rcases hs with e | e | e | e | e | e | e | e
    · simp [e] at h; omega
    · simp [e] at h; omega
    · simp [e] at h; omega
    · apply five_leg_spiders n hn T _ bound
      have one : T.branchDegrees.length≤1 := by simp [e]
      simpa [FinTree.IsSpider,FinTree.branchDegrees] using one
    · simp [e] at h; omega
    · exact double_hub_five_leaf_trees T (Or.inr e)
    · exact double_hub_five_leaf_trees T (Or.inl e)
    · exact triple n T e

end GracefulTrees
