import ArnouxRauzy.Algebra

/-! Parsing both ends of a factor against the blocks of a left Arnoux–Rauzy morphism. -/

namespace ArnouxRauzy

variable {d : Nat}

def leftPad (a : Fin d) (u : List (Fin d)) : List (Fin d) :=
  match u with
  | [] => []
  | b :: _ => if b = a then [] else [a]

def rightPad (a : Fin d) (u : List (Fin d)) : List (Fin d) :=
  if u.getLast? = some a then [a] else []

theorem leftPad_cases (a : Fin d) (u : List (Fin d)) : leftPad a u = [] ∨ leftPad a u = [a] := by
  cases u with
  | nil => exact Or.inl rfl
  | cons b t => by_cases h : b = a <;> simp [leftPad, h]

theorem rightPad_cases (a : Fin d) (u : List (Fin d)) : rightPad a u = [] ∨ rightPad a u = [a] := by
  by_cases h : u.getLast? = some a <;> simp [rightPad, h]

private theorem rightPad_cons (a b : Fin d) {t : List (Fin d)} (h : t ≠ []) :
    rightPad a (b :: t) = rightPad a t := by
  cases t <;> simp_all [rightPad, List.getLast?_cons]

private theorem parse_prefix (a : Fin d) (w : List (Fin d)) {u : List (Fin d)}
    (h : u <+: arMorph a w) : ∃ x, x <+: w ∧ u = arMorph a x ++ rightPad a u := by
  induction w generalizing u with
  | nil =>
    have := List.prefix_nil.mp h
    subst u
    exact ⟨[], List.prefix_rfl, by simp [rightPad]⟩
  | cons b w ih =>
    by_cases hb : b = a
    · subst b
      simp only [arMorph_cons, ↓reduceIte, List.singleton_append] at h
      rcases List.prefix_cons_iff.mp h with rfl | ⟨u, rfl, hu⟩
      · exact ⟨[], by simp, by simp [rightPad]⟩
      · cases u with
        | nil => exact ⟨[], by simp, by simp [rightPad]⟩
        | cons c t =>
          obtain ⟨x, hx, he⟩ := ih hu
          exact ⟨a :: x, (List.prefix_cons_inj _).mpr hx, by
            simpa [rightPad_cons a a (List.cons_ne_nil c t)] using he⟩
    · simp only [arMorph_cons, ite_eq_right hb, List.cons_append, List.nil_append] at h
      rcases List.prefix_cons_iff.mp h with rfl | ⟨u, rfl, hu⟩
      · exact ⟨[], by simp, by simp [rightPad]⟩
      rcases List.prefix_cons_iff.mp hu with rfl | ⟨t, rfl, ht⟩
      · exact ⟨[], by simp, by simp [rightPad]⟩
      obtain ⟨x, hx, he⟩ := ih ht
      refine ⟨b :: x, (List.prefix_cons_inj _).mpr hx, ?_⟩
      have hp : rightPad a (a :: b :: t) = rightPad a t := by
        cases t with
        | nil => simp [rightPad, hb]
        | cons c t => rw [rightPad_cons _ _ (by simp), rightPad_cons _ _ (by simp)]
      simp only [arMorph_cons, ite_eq_right hb, List.cons_append, List.nil_append, hp]
      rw [← he]

private theorem align_start (a : Fin d) (w : List (Fin d)) {u : List (Fin d)}
    (h : u <:+: arMorph a w) :
    ∃ y, y <:+ w ∧ leftPad a u ++ u <+: arMorph a y := by
  induction w generalizing u with
  | nil =>
    have hn : u = [] := by simpa using h.length_le
    subst u
    exact ⟨[], List.suffix_rfl, List.prefix_rfl⟩
  | cons b w ih =>
    have fromTail (hi : u <:+: arMorph a w) :
        ∃ y, y <:+ b :: w ∧ leftPad a u ++ u <+: arMorph a y := by
      obtain ⟨y, hy, hp⟩ := ih hi
      exact ⟨y, hy.trans (List.suffix_cons _ _), hp⟩
    obtain ⟨p, s, he⟩ := h
    cases p with
    | nil =>
      have hp : u <+: arMorph a (b :: w) := ⟨s, he⟩
      have hstart : leftPad a u = [] := by
        by_cases hb : b = a <;> simp only [arMorph_cons, hb, ↓reduceIte, List.cons_append,
          List.nil_append, List.prefix_cons_iff] at hp <;>
          rcases hp with rfl | ⟨t, rfl, _⟩ <;> simp [leftPad]
      exact ⟨b :: w, List.suffix_rfl, by simpa [hstart] using hp⟩
    | cons z p =>
      by_cases hb : b = a
      · have ht : z = a ∧ p ++ u ++ s = arMorph a w := by simpa [hb] using he
        exact fromTail ⟨p, s, ht.2⟩
      · have ht : z = a ∧ p ++ u ++ s = b :: arMorph a w := by simpa [hb] using he
        cases p with
        | cons t p =>
          have ht : t = b ∧ p ++ u ++ s = arMorph a w := by simpa using ht.2
          exact fromTail ⟨p, s, ht.2⟩
        | nil =>
          have hu : u ++ s = b :: arMorph a w := ht.2
          cases u with
          | nil => exact ⟨[], by simp, by simp [leftPad]⟩
          | cons c t =>
            simp only [List.cons_append, List.cons.injEq] at hu
            obtain ⟨hc, tail_eq⟩ := hu
            subst c
            refine ⟨b :: w, List.suffix_rfl, s, ?_⟩
            simp [leftPad, hb, tail_eq]

theorem morph_infix (a : Fin d) {u w : List (Fin d)} (h : u <:+: w) :
    arMorph a u <:+: arMorph a w := by
  obtain ⟨p, s, rfl⟩ := h
  exact ⟨arMorph a p, arMorph a s, by simp only [arMorph_append]⟩

theorem extend_left (a : Fin d) {u w : List (Fin d)} (h : u <:+: arMorph a w) :
    leftPad a u ++ u <:+: arMorph a w := by
  obtain ⟨y, hy, hp⟩ := align_start a w h
  exact hp.isInfix.trans (morph_infix a hy.isInfix)

/-- A noncentral first letter borrows the preceding a. A terminal a is left
    outside the decoded blocks, including when it is itself a complete block. -/
theorem parse_factor (a : Fin d) {u w : List (Fin d)} (h : u <:+: arMorph a w) :
    ∃ x, x <:+: w ∧ leftPad a u ++ u = arMorph a x ++ rightPad a u := by
  obtain ⟨y, hy, hp⟩ := align_start a w h
  obtain ⟨x, hx, he⟩ := parse_prefix a y hp
  refine ⟨x, hx.isInfix.trans hy.isInfix, ?_⟩
  cases u with
  | nil => exact he
  | cons b t =>
    by_cases hb : b = a
    · simpa [leftPad, hb] using he
    · simpa only [leftPad, ite_eq_right hb, List.singleton_append,
        rightPad_cons a a (List.cons_ne_nil b t)] using he

theorem arPrefix_mono (Δ : Nat → Fin d) {m n : Nat} (h : m ≤ n) :
    arPrefix Δ m <+: arPrefix Δ n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (arPrefix_prefix_succ Δ n)

theorem common_prefix_level {Δ : Nat → Fin d} {u v : List (Fin d)}
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v) :
    ∃ m, u <:+: arPrefix Δ m ∧ v <:+: arPrefix Δ m := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  exact ⟨max i j, hi.trans (arPrefix_mono Δ (le_max_left _ _)).isInfix,
    hj.trans (arPrefix_mono Δ (le_max_right _ _)).isInfix⟩

end ArnouxRauzy
