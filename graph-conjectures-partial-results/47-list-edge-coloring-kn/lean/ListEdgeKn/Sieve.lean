import Std

namespace ListEdgeKn.Solution.Sieve

private def total (xs : List α) (f : α → Int) := (xs.map f).sum

private theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem total_scale (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons] at *; grind

def covered (le : β → β → Bool) (k : β) (rows : List (β × Int)) :=
  total rows fun hw => if le hw.1 k then hw.2 else 0

/-- Supply subgroup keys in descending topological order. -/
def coefficients (le : β → β → Bool) : List β → List (β × Int)
  | [] => []
  | h :: hs =>
    let rows := coefficients le hs
    (h,1 - covered le h rows) :: rows

private theorem covered_one (le : β → β → Bool) (refl : ∀ h, le h h)
    (keys : List β) (order : keys.Pairwise (fun h k => le h k = false))
    (k : β) (hk : k ∈ keys) : covered le k (coefficients le keys) = 1 := by
  induction keys with
  | nil => simp at hk
  | cons h hs ih =>
    obtain ⟨seq, ord⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hk with rfl | hmem
    · simp [coefficients, covered, total, refl]
    · simpa [coefficients, covered, total, seq k hmem] using ih ord hmem

private theorem covered_zero (le : β → β → Bool) (keys : List β) (k : β)
    (h : ∀ j ∈ keys, le j k = false) : covered le k (coefficients le keys) = 0 := by
  induction keys with
  | nil => rfl
  | cons j js ih =>
    have hz := ih (fun b hb => h b (by simp [hb]))
    simpa [covered, total, coefficients, h j (by simp)] using hz

def fixedTrace (objects : List α) (weight : α → Int) (stab : α → β)
    (le : β → β → Bool) (h : β) := total objects fun x => if le h (stab x) then weight x else 0

private theorem transpose (rows : List (β × Int)) (objects : List α) (weight : α → Int)
    (stab : α → β) (le : β → β → Bool) :
    total rows (fun hw => hw.2 * fixedTrace objects weight stab le hw.1) =
      total objects (fun x => weight x * covered le (stab x) rows) := by
  induction rows with
  | nil => induction objects with
    | nil => rfl
    | cons x xs ih => simpa [covered, total] using ih
  | cons hw rows ih =>
    change hw.2 * fixedTrace objects weight stab le hw.1 +
      total rows (fun a => a.2 * fixedTrace objects weight stab le a.1) = _
    rw [ih]
    have h (x : α) : weight x * covered le (stab x) (hw :: rows) =
        hw.2 * (if le hw.1 (stab x) then weight x else 0) +
        weight x * covered le (stab x) rows := by
      simp only [covered, total, List.map_cons, List.sum_cons]
      split <;> grind
    simp only [h, total_add, total_scale, fixedTrace]

/-- Signed fixed traces recover precisely the mass of objects with listed stabilizers.
The order and cutoff conditions express an upward-closed collection of stabilizers. -/
theorem signed_stabilizer_sieve [DecidableEq β] (objects : List α) (weight : α → Int)
    (stab : α → β) (le : β → β → Bool) (refl : ∀ h, le h h)
    (keys : List β) (order : keys.Pairwise (fun h k => le h k = false))
    (cutoff : ∀ x, stab x ∉ keys → ∀ j ∈ keys, le j (stab x) = false) :
    ((coefficients le keys).map (fun hw => hw.2 * fixedTrace objects weight stab le hw.1)).sum =
    (objects.map (fun x => if stab x ∈ keys then weight x else 0)).sum := by
  change total _ _ = total _ _
  rw [transpose]
  apply congrArg (total objects)
  funext x
  by_cases hx : stab x ∈ keys
  · simp [hx, covered_one le refl keys order _ hx]
  · simp [hx, covered_zero le keys _ (cutoff x hx)]

end ListEdgeKn.Solution.Sieve
