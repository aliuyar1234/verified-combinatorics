import TuzaSplit.Order4
import TuzaSplit.Order5
import TuzaSplit.Order6
import TuzaSplit.Kernel
import TuzaSplit.Order8
import TuzaSplit.Order7
import TuzaSplit.Elimination
import TuzaSplit.Twins
import TuzaSplit.Targets
import TuzaSplit.Designs
import TuzaSplit.Matching
import TuzaSplit.PathExample

namespace TuzaSplit

/-- Baseline sanity theorem: a graph with `ν = 0` (triangle-free) has a 0-edge cover. -/
theorem empty_cover_of_triangleFree {n : Nat} (G : FinGraph n) (h : G.TriPackingAtMost 0) :
    G.HasTriCoverAtMost 0 := by
  refine ⟨[], Nat.le_refl 0, fun _ he => by simp at he, fun t ht => ?_⟩
  exact False.elim (h ⟨fun _ => t, fun _ => ht, fun i j ne => False.elim (ne (Fin.ext (by omega)))⟩)

/-- Unboundedly many low-degree vertices can be attached to a clique of order
at most sixteen, with arbitrary pairs of neighbors and arbitrary multiplicities. -/
theorem tuza_clique_at_most_sixteen_low_degree (hk : k ≤ 16) (G : FinGraph n)
    (f : Fin k → Fin n) (inc : ∀ i j, i < j → f i < f j)
    (clique : ∀ i j, i < j → G.adj (f i) (f j) = true)
    (low : ∀ x, (∀ i, f i ≠ x) → AtMostTwoNeighbors G x)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) :=
  tuza_of_clique_design (core_design_through_sixteen hk) G f inc clique low hv

/-- Boolean clique witness in the form used by the frozen split predicate. -/
theorem tuza_split_low_degree (G : FinGraph n) (cl : Fin n → Bool)
    (small : ((List.finRange n).filter cl).length ≤ 16)
    (clique : ∀ u v, u ≠ v → cl u = true → cl v = true → G.adj u v = true)
    (low : ∀ x, cl x = false → AtMostTwoNeighbors G x)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  let xs := (List.finRange n).filter cl
  let f (i : Fin xs.length) := xs[i.val]
  have sorted : (List.finRange n).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_finRange]
    exact lt
  have inc (i j : Fin xs.length) (lt : i < j) : f i < f j :=
    List.pairwise_iff_getElem.mp (sorted.filter cl) _ _ i.isLt j.isLt lt
  have member (i : Fin xs.length) : cl (f i) = true :=
    (List.mem_filter.mp (show f i ∈ xs from List.getElem_mem ..)).2
  apply tuza_clique_at_most_sixteen_low_degree small G f inc
    (fun i j lt => clique _ _ (Fin.ne_of_lt (inc i j lt)) (member i) (member j)) _ hv
  intro x absent
  apply low
  cases eq : cl x with
  | false => rfl
  | true =>
    have hx : x ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange x,eq⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    exact False.elim (absent ⟨i,hi⟩ he)

/-- Applies in particular for a seven-vertex clique part and a bound of
eleven, or an eight-vertex clique part and a bound of fourteen. -/
theorem tuza_split_of_clique_edge_budget (G : FinGraph n) (hs : G.IsSplitCliqueAtMost k)
    (budget : chooseTwo k ≤ 2*v) : G.HasTriCoverAtMost (2*v) := by
  obtain ⟨C,len,hit⟩ := split_clique_edge_cover G hs
  exact ⟨C,Nat.le_trans len budget,hit⟩

/-- The all-order degree theorem also discharges the frozen target at order three. -/
theorem tuza_split_clique_three : Target_Tuza_Split_Clique 3 := by
  intro n v G hs hv
  obtain ⟨cl,len,complete,hind⟩ := hs
  apply tuza_split_degree_three G _ hv
  refine ⟨cl,complete,hind,fun x hx => ?_⟩
  apply Nat.le_trans _ len
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _)
  intro a ha
  have ⟨inside,adj⟩ := List.mem_filter.mp ha
  refine List.mem_filter.mpr ⟨inside,?_⟩
  cases eq : cl a with
  | true => rfl
  | false => have := hind x a hx eq; grind

theorem tuza_split_k4 : Target_Tuza_Split_Clique 4 := by
  intro n v G ⟨cl,lim,complete,hind⟩ hv
  by_cases eq : ((List.finRange n).filter cl).length = 4
  · exact Pattern.exactOrder4 G cl eq complete hind hv
  · exact tuza_split_clique_three n v G ⟨cl,by omega,complete,hind⟩ hv

theorem tuza_split_k5 : Target_Tuza_Split_Clique 5 := by
  intro n v G ⟨cl,lim,complete,hind⟩ hv
  by_cases eq : ((List.finRange n).filter cl).length = 5
  · exact Pattern.exactOrder5 G cl eq complete hind hv
  · exact tuza_split_k4 n v G ⟨cl,by omega,complete,hind⟩ hv

theorem tuza_split_k6 : Target_Tuza_Split_Clique 6 := by
  intro n v G ⟨cl,lim,complete,hind⟩ hv
  by_cases eq : ((List.finRange n).filter cl).length = 6
  · exact Pattern.exactOrder6 G cl eq complete hind hv
  · exact tuza_split_k5 n v G ⟨cl,by omega,complete,hind⟩ hv

theorem tuza_split_k7 : Target_Tuza_Split_K7 := by
  intro n v G ⟨cl,lim,complete,hind⟩ hv
  by_cases eq : ((List.finRange n).filter cl).length = 7
  · exact Pattern.exactOrder7 G cl eq complete hind hv
  · exact tuza_split_k6 n v G ⟨cl,by omega,complete,hind⟩ hv

theorem tuza_split_k8 : Target_Tuza_Split_K8 := by
  intro n v G ⟨cl,lim,complete,hind⟩ hv
  by_cases eq : ((List.finRange n).filter cl).length = 8
  · exact Pattern.exactOrder8 G cl eq complete hind hv
  · exact tuza_split_k7 n v G ⟨cl,by omega,complete,hind⟩ hv

/-- Retain the original clique, the center side of a minimum incidence cover,
and one degree-two representative for each base on its other side. -/
theorem tuza_split_konig_kernel (G : FinGraph n) (cl : Fin n → Bool)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false) :
    ∃ X : Kernel.Exact G cl, X.graph.IsSplitCliqueAtMost ((List.finRange n).filter cl).length := by
  obtain ⟨X⟩ := Kernel.exactKernel G cl complete hind
  exact ⟨X,X.split complete hind⟩

theorem split_exact_kernel_bound (G : FinGraph n) (hs : G.IsSplitCliqueAtMost k) :
    ∃ m ≤ k + chooseTwo k, ∃ H : FinGraph m, H.IsSplitCliqueAtMost k ∧
      (∀ v, G.TriPackingAtMost v ↔ H.TriPackingAtMost v) ∧
      (∀ c, G.HasTriCoverAtMost c ↔ H.HasTriCoverAtMost c) := by
  obtain ⟨cl,lim,complete,hind⟩ := hs
  obtain ⟨X,clique⟩ := tuza_split_konig_kernel G cl complete hind
  have mono (a b : Nat) (h : a ≤ b) : chooseTwo a ≤ chooseTwo b := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => simp only [chooseTwo]; omega
  have edges := mono _ _ lim
  have bound := X.total
  obtain ⟨cl',small,hc,hi⟩ := clique
  exact ⟨_,by omega,X.graph,⟨cl',Nat.le_trans small lim,hc,hi⟩,X.packing,X.covering⟩

theorem split_eight_exact_kernel (G : FinGraph n) (hs : G.IsSplitCliqueAtMost 8) :
    ∃ m ≤ 36, ∃ H : FinGraph m, H.IsSplitCliqueAtMost 8 ∧
      (∀ v, G.TriPackingAtMost v ↔ H.TriPackingAtMost v) ∧
      (∀ c, G.HasTriCoverAtMost c ↔ H.HasTriCoverAtMost c) := by
  exact split_exact_kernel_bound G hs

end TuzaSplit
