namespace TuranK4Minus.OrbitClosure

/-- Edge lists are compared by membership, so ordering and repetitions are immaterial. -/
def Same (a b : List α) := ∀ x, x ∈ a ↔ x ∈ b

inductive Covered (rep : ι → List α) (move : σ → α → α) : List α → Prop where
  | seed (i : ι) : Covered rep move (rep i)
  | rename (p : σ) : Covered rep move xs → Covered rep move (xs.map (move p))
  | congr : Same xs ys → Covered rep move xs → Covered rep move ys

inductive Forbidden (bad : κ → List α) (move : σ → α → α) : List α → Prop where
  | contains (i : κ) : bad i ⊆ xs → Forbidden bad move xs
  | rename (p : σ) : Forbidden bad move xs → Forbidden bad move (xs.map (move p))
  | enlarge : xs ⊆ ys → Forbidden bad move xs → Forbidden bad move ys

/-- One check per representative and single-edge addition suffices to classify
all edge sets. A duplicate edge is allowed in the induction. -/
theorem exhaustive (rep : ι → List α) (bad : κ → List α) (move : σ → α → α)
    (valid : α → Prop) (onto : ∀ p y, valid y → ∃ x, valid x ∧ move p x = y)
    (empty : Covered rep move [])
    (step : ∀ i x, valid x → Covered rep move (x :: rep i) ∨ Forbidden bad move (x :: rep i))
    (edges : List α) (within : ∀ e ∈ edges, valid e) : Covered rep move edges ∨ Forbidden bad move edges := by
  have add {xs} (h : Covered rep move xs) (e : α) (ve : valid e) :
      Covered rep move (e::xs) ∨ Forbidden bad move (e::xs) := by
    induction h generalizing e with
    | seed i => exact step i e ve
    | rename p _ ih =>
      obtain ⟨x,vx,rfl⟩ := onto p e ve
      rcases ih x vx with h | h
      · exact Or.inl (.rename p h)
      · exact Or.inr (.rename p h)
    | congr he _ ih =>
      rename_i xs ys _
      have he' : Same (e::xs) (e::ys) := fun z => by simp only [List.mem_cons, he z]
      rcases ih e ve with h | h
      · exact Or.inl (.congr he' h)
      · exact Or.inr (.enlarge (fun z hz => (he' z).mp hz) h)
  induction edges with
  | nil => exact Or.inl empty
  | cons e xs ih =>
    rcases ih (fun a ha => within a (by simp [ha])) with h | h
    · exact add h e (within e (by simp))
    · exact Or.inr (.enlarge (fun _ hh => List.mem_cons_of_mem _ hh) h)

end TuranK4Minus.OrbitClosure
