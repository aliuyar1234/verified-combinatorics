import GracefulTrees.Defs

namespace GracefulTrees

private def tally {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem tallyAdd {α : Type} (xs : List α) (f g : α → Nat) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + tally xs _ = (f x + tally xs f) + (g x + tally xs g)
    rw [ih]; omega

private theorem transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    tally xs (fun x => tally ys (f x)) = tally ys (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys with | nil => rfl | cons y ys ih => simpa [tally] using ih
  | cons x xs ih =>
    change tally ys (f x) + tally xs _ = tally ys (fun y => f x y + tally xs (fun z => f z y))
    rw [tallyAdd, ih]

private theorem countFilter {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = tally xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp_all [tally, Nat.add_comm]

/-- Each edge contributes once to the degree of each endpoint. -/
theorem FinTree.sum_degrees {n : Nat} (T : FinTree n) :
    ((List.finRange n).map T.deg).sum = 2 * (n-1) := by
  let xs := List.finRange n
  let above (u v : Fin n) := if decide (u.val < v.val) && T.adj u v then 1 else 0
  have splitCell (u v : Fin n) : (if T.adj u v then 1 else 0) = above u v + above v u := by
    by_cases h : u = v
    · subst v; simp [above, T.loopless]
    · have diff : u.val ≠ v.val := fun e => h (Fin.ext e)
      by_cases lt : u.val < v.val
      · simp [above, lt, show ¬v.val < u.val by omega]
      · simp [above, lt, show v.val < u.val by omega, T.symm v u]
  have degree (u : Fin n) : T.deg u = tally xs (above u) + tally xs (fun v => above v u) := by
    rw [FinTree.deg, countFilter]
    rw [show (fun x => if T.adj u x then 1 else 0) = _ from funext (splitCell u)]
    exact tallyAdd xs _ _
  have edges : tally xs (fun u => tally xs (above u)) = n-1 := by
    have h := T.edgeCount_eq
    simp only [edgeList, List.length_flatMap, List.length_map, countFilter] at h
    exact h
  change tally xs T.deg = _
  rw [show T.deg = _ from funext degree, tallyAdd, ← transpose xs xs above, edges]
  omega

private theorem FinTree.positive_degree {n : Nat} (T : FinTree n) (hn : 2 ≤ n) (u : Fin n) :
    0 < T.deg u := by
  let v : Fin n := if u.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have diff : u ≠ v := by
    intro eq
    have h := congrArg Fin.val eq
    simp only [v] at h
    split at h <;> simp only at h <;> omega
  obtain ⟨p, first, last, walk⟩ := T.connected u v
  cases p with
  | nil => simp at first
  | cons x tail =>
    have eq : x = u := by simpa using first
    subst x
    cases tail with
    | nil => simp_all
    | cons y ys =>
      have edge : T.adj u y = true := walk 0 (by simp)
      have mem : y ∈ (List.finRange n).filter (T.adj u) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, edge⟩
      exact List.length_pos_of_mem mem

private theorem excessIdentity {α : Type} (xs : List α) (d : α → Nat) (pos : ∀ v, 0 < d v) :
    tally xs d + (xs.filter (fun v => d v == 1)).length =
      2 * xs.length + (((xs.filter (fun v => decide (3 ≤ d v))).map (fun v => d v - 2)).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change d x + tally xs d + _ = _
    have := pos x
    by_cases one : d x = 1
    · simp [one] <;> omega
    · by_cases big : 3 ≤ d x
      · simp [one, big]; omega
      · simp [one, big]; omega

/-- The ordered list of branch degrees, in the original vertex numbering. -/
def FinTree.branchDegrees {n : Nat} (T : FinTree n) :=
  ((List.finRange n).filter fun v => decide (3 ≤ T.deg v)).map T.deg

theorem FinTree.leaves_eq_excess {n : Nat} (T : FinTree n) (hn : 2 ≤ n) :
    T.leafCount = 2 + (T.branchDegrees.map fun d => d-2).sum := by
  have h := excessIdentity (List.finRange n) T.deg (T.positive_degree hn)
  unfold tally at h
  rw [T.sum_degrees, List.length_finRange] at h
  unfold FinTree.leafCount FinTree.branchDegrees
  rw [List.map_map]
  change _ = 2 + (((List.finRange n).filter _).map (fun v => T.deg v-2)).sum
  omega

private theorem shapes (ds : List Nat) (big : ∀ d ∈ ds, 3 ≤ d) (h : (ds.map fun d => d-2).sum ≤ 3) :
    ds ∈ [[], [3], [4], [5], [3,3], [3,4], [4,3], [3,3,3]] := by
  cases ds with
  | nil => simp
  | cons a ds =>
    have ha := big a (by simp)
    cases ds with
    | nil =>
      simp at h ⊢
      omega
    | cons b ds =>
      have hb := big b (by simp)
      cases ds with
      | nil =>
        simp at h ⊢
        omega
      | cons c ds =>
        have hc := big c (by simp)
        cases ds with
        | nil => simp at h ⊢; omega
        | cons e ds =>
          have he := big e (by simp)
          simp at h
          omega

/-- At most five leaves allow exactly these branch-degree lists, up to order.
This counts the branch vertices without choosing paths between them. -/
theorem FinTree.five_leaf_branch_degrees {n : Nat} (T : FinTree n) (hn : 2 ≤ n)
    (bound : T.leafCount ≤ 5) :
    T.branchDegrees ∈ [[], [3], [4], [5], [3,3], [3,4], [4,3], [3,3,3]] := by
  apply shapes
  · intro d hd
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
    simpa using (List.mem_filter.mp hv).2
  · rw [T.leaves_eq_excess hn] at bound
    omega

end GracefulTrees
