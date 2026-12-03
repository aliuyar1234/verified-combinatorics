import ArnouxRauzy.Reversal

/-! Finite covers of all short factors, uniformly over every continuation of a directive. -/

namespace ArnouxRauzy

variable {d : Nat}

theorem central_conjugacy (ds : List (Fin d)) (w : List (Fin d)) :
    arCompose ds w ++ central ds = central ds ++ (arCompose ds w.reverse).reverse := by
  induction ds with
  | nil => simp [arCompose, central]
  | cons a ds ih =>
    calc
      _ = arMorph a (arCompose ds w ++ central ds) ++ [a] := by
        simp [central, arCompose, arMorph_append]
      _ = arMorph a (central ds) ++ (arMorph a (arCompose ds w.reverse).reverse ++ [a]) := by
        rw [ih, arMorph_append, List.append_assoc]
      _ = _ := by simp [morph_reverse, central, arCompose]

theorem central_length_ge (ds : List (Fin d)) : ds.length ≤ (central ds).length := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds b ih =>
    have pos : arCompose ds [b] ≠ [] := by
      intro e
      have last : (arCompose ds [b]).getLast? = some b := last_compose ds [b]
      simp [e] at last
    have bound : 0 < (arCompose ds [b]).length := List.length_pos_iff.mpr pos
    simp only [central_snoc, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem compose_nil_word (ds : List (Fin d)) : arCompose ds [] = [] := by
  induction ds with
  | nil => rfl
  | cons a ds ih => simp [arCompose, ih]

theorem finite_cover (ds : List (Fin d)) {w u : List (Fin d)} (ne : u ≠ [])
    (cap : u.length ≤ (central ds).length + 1) (hu : u <:+: arCompose ds w) :
    ∃ b, u <:+: arCompose ds [b] ++ central ds := by
  induction w with
  | nil =>
    have := hu.length_le
    simp only [compose_nil_word, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
    exact (ne this).elim
  | cons b w ih =>
    change u <:+: arCompose ds ([b] ++ w) at hu
    rw [compose_append_word] at hu
    rcases List.infix_append_iff_ne_nil.mp hu with left | right | ⟨x, y, nx, _, rfl, hx, hy⟩
    · exact ⟨b, List.infix_append_of_infix_left left⟩
    · exact ih right
    · have z : central ds <+: arCompose ds w ++ central ds := by
        rw [central_conjugacy]; exact List.prefix_append _ _
      have yp : y <+: central ds := List.prefix_of_prefix_length_le
        (List.prefix_append_of_prefix hy) z (by
          simp only [List.length_append] at cap
          have := List.length_pos_iff.mpr nx
          omega)
      exact ⟨b, List.infix_append_iff.mpr (.inr (.inr ⟨x, y, rfl, hx, yp⟩))⟩

theorem directive_cover {Δ : Nat → Fin d} (k : Nat) {u : List (Fin d)} (ne : u ≠ [])
    (cap : u.length ≤ (central ((List.range k).map Δ)).length + 1) (hu : IsARFactor Δ u) :
    ∃ b, u <:+: arCompose ((List.range k).map Δ) [b] ++ central ((List.range k).map Δ) := by
  obtain ⟨j, hj⟩ := hu
  have factor := hj.trans (arPrefix_mono Δ (show j ≤ k + j by omega)).isInfix
  rw [arPrefix_split] at factor
  exact finite_cover _ ne cap factor

end ArnouxRauzy
