import ArnouxRauzy.Cuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Balance and separation of all factors supported on two letters, in arbitrary dimension. -/

namespace ArnouxRauzy

variable {d : Nat}

theorem single_count (w : List (Fin d)) (b : Fin d) : wordBinom w [b] = w.count b := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [wordBinom, ih, List.count_cons, Nat.add_comm]

theorem decoded_counts {a : Fin d} {u x : List (Fin d)}
    (he : leftPad a u ++ u = arMorph a x ++ rightPad a u) :
    (leftPad a u).length + wordBinom u [a] = x.length + (rightPad a u).length ∧
      ∀ b, b ≠ a → wordBinom u [b] = wordBinom x [b] := by
  constructor
  · have h := congrArg (wordBinom · [a]) he
    rcases leftPad_cases a u with l | l <;> rcases rightPad_cases a u with r | r <;>
      simpa only [single_append, single_morph_center, l, r, wordBinom, ↓reduceIte,
        List.length_cons, List.length_nil, Nat.add_zero] using h
  · intro b hb
    have h := congrArg (wordBinom · [b]) he
    rcases leftPad_cases a u with l | l <;> rcases rightPad_cases a u with r | r <;>
      simpa [single_append, l, r, wordBinom, Ne.symm hb, single_morph_other hb] using h

private theorem pad_bounds (a : Fin d) (u : List (Fin d)) :
    (leftPad a u).length ≤ 1 ∧ (rightPad a u).length ≤ 1 := by
  rcases leftPad_cases a u with l | l <;> rcases rightPad_cases a u with r | r <;> simp [l, r]

private theorem sum_two_letters {a b : Fin d} (hab : a ≠ b) {u : List (Fin d)}
    (hs : u ⊆ [a, b]) : wordBinom u [a] + wordBinom u [b] = u.length := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    have hc := hs (List.mem_cons_self (a := c) (l := u))
    have ht : u ⊆ [a, b] := fun _ h ↦ hs (List.mem_cons_of_mem _ h)
    rcases (show c = a ∨ c = b by simpa using hc) with h | h <;>
      simp [wordBinom, h, hab, Ne.symm hab] <;> have := ih ht <;> omega

private theorem decoded_support {a b : Fin d} {u x : List (Fin d)} (hs : u ⊆ [a, b])
    (he : leftPad a u ++ u = arMorph a x ++ rightPad a u) : x ⊆ [a, b] := by
  intro c hc
  by_contra hn
  have ca : c ≠ a := by intro e; simp [e] at hn
  have cu : c ∉ u := fun h ↦ hn (hs h)
  have eq := (decoded_counts he).2 c ca
  rw [single_count, single_count, List.count_eq_zero.mpr cu] at eq
  exact (List.count_eq_zero.mp eq.symm) hc

/-- The balance inequality is restricted to factors on the same two specified letters. -/
def BinaryBalanced (w : List (Fin d)) : Prop :=
  ∀ (a b : Fin d), a ≠ b → ∀ u v : List (Fin d), u <:+: w → v <:+: w →
    u ⊆ [a, b] → v ⊆ [a, b] → u.length = v.length → wordBinom u [b] ≤ wordBinom v [b] + 1

private theorem separated_step {a b : Fin d} (hab : a ≠ b) {w : List (Fin d)}
    (bal : BinaryBalanced w) {u v : List (Fin d)} (hu : u <:+: arMorph a w)
    (hv : v <:+: arMorph a w) (su : u ⊆ [a, b]) (sv : v ⊆ [a, b]) (len : u.length = v.length) :
    wordBinom u [b] ≤ wordBinom v [b] + 1 := by
  obtain ⟨x, hx, ex⟩ := parse_factor a hu
  obtain ⟨y, hy, ey⟩ := parse_factor a hv
  obtain ⟨xu, xb⟩ := decoded_counts ex
  obtain ⟨yv, yb⟩ := decoded_counts ey
  by_contra bad
  have le : x.length ≤ y.length := by
    have := pad_bounds a u
    have := pad_bounds a v
    have := sum_two_letters hab su
    have := sum_two_letters hab sv
    omega
  have pf := List.take_prefix x.length y
  have h := bal a b hab x (y.take x.length) hx (pf.isInfix.trans hy) (decoded_support su ex)
    (List.Subset.trans pf.subset (decoded_support sv ey)) (by simp [le])
  have cnt := pf.count_le b
  rw [← single_count, ← single_count] at cnt
  have := xb b hab.symm
  have := yb b hab.symm
  omega

private theorem swap_support {u : List (Fin d)} {a b : Fin d} (s : u ⊆ [a, b]) : u ⊆ [b, a] := by
  intro c hc
  simpa [or_comm] using s hc

theorem binaryBalanced_morph (c : Fin d) {w : List (Fin d)} (bal : BinaryBalanced w) :
    BinaryBalanced (arMorph c w) := by
  intro a b hab u v hu hv su sv len
  by_cases ca : c = a
  · subst c
    exact separated_step hab bal hu hv su sv len
  by_cases cb : c = b
  · subst c
    have h := separated_step hab.symm bal hv hu (swap_support sv) (swap_support su) len.symm
    have := sum_two_letters hab su
    have := sum_two_letters hab sv
    omega
  obtain ⟨x, _, ex⟩ := parse_factor c hu
  obtain ⟨e, h⟩ := decoded_counts ex
  have miss : c ∉ u := fun hc ↦ by simpa [ca, cb] using su hc
  rw [single_count, List.count_eq_zero.mpr miss] at e
  have cap := (pad_bounds c u).1
  have xb := h b (Ne.symm cb)
  have bound : wordBinom x [b] ≤ x.length := by
    simpa only [single_count] using (List.count_le_length (l := x) (a := b))
  omega

theorem binaryBalanced_compose (ds : List (Fin d)) (seed : Fin d) :
    BinaryBalanced (arCompose ds [seed]) := by
  induction ds with
  | nil =>
    intro _ b _ u _ hu _ _ _ _
    have h := hu.length_le
    change u.length ≤ 1 at h
    rw [single_count]
    have := List.count_le_length (l := u) (a := b)
    omega
  | cons c ds ih => exact binaryBalanced_morph c ih

/-- The sum of letter counts in all prefixes, including the whole word. -/
theorem prefix_mass (b : Fin d) (w : List (Fin d)) :
    ∑ i ∈ Finset.range (w.length + 1), wordBinom (w.take i) [b] =
      wordBinom w [b] + ∑ c, wordBinom w [b, c] := by
  induction w with
  | nil => simp [wordBinom]
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    by_cases h : a = b <;>
      simp [wordBinom, h, Finset.sum_add_distrib, ih, ← length_eq_sum, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm]

/-- After a mismatch at the first position, equal pair counts force a discrepancy
    of at least two in equal-length prefixes of the tails. -/
theorem first_mismatch {b c : Fin d} {p q : List (Fin d)} (bc : b ≠ c)
    (h : BinomEquiv 2 (b :: p) (c :: q)) :
    ∃ i, i ≤ p.length ∧ wordBinom (p.take i) [b] + 2 ≤ wordBinom (q.take i) [b] := by
  have len : p.length = q.length := by simpa using length_of_two h
  obtain ⟨s, t⟩ := two_iff.mp h
  have mass : ∑ i ∈ Finset.range (p.length + 2), wordBinom ((b :: p).take i) [b] =
      ∑ i ∈ Finset.range (p.length + 2), wordBinom ((c :: q).take i) [b] := by
    calc
      _ = wordBinom (b :: p) [b] + ∑ a, wordBinom (b :: p) [b, a] := prefix_mass b _
      _ = wordBinom (c :: q) [b] + ∑ a, wordBinom (c :: q) [b, a] := by simp only [s, t]
      _ = _ := by rw [len]; exact (prefix_mass b _).symm
  by_contra! miss
  apply (ne_of_gt (Finset.sum_lt_sum (f := fun i ↦ wordBinom ((c :: q).take i) [b])
    (g := fun i ↦ wordBinom ((b :: p).take i) [b]) ?_ ?_)) mass
  · intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j ≤ p.length := by have := Finset.mem_range.mp hi; omega
      have := miss j hj
      simp [wordBinom, bc.symm]
      omega
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simp [wordBinom, bc.symm]⟩

theorem binary_factor_separation {w u v : List (Fin d)} (bal : BinaryBalanced w)
    {a b : Fin d} (ab : a ≠ b) (hu : u <:+: w) (hv : v <:+: w)
    (su : u ⊆ [a, b]) (sv : v ⊆ [a, b]) (h : BinomEquiv 2 u v) : u = v := by
  induction u generalizing v with
  | nil => have eq := length_of_two h; simpa using eq.symm
  | cons z p ih =>
    cases v with
    | nil => have eq := length_of_two h; simp at eq
    | cons t q =>
      have hp := (List.suffix_cons z p).isInfix.trans hu
      have hq := (List.suffix_cons t q).isInfix.trans hv
      have sp := List.Subset.trans (List.suffix_cons z p).subset su
      have sq := List.Subset.trans (List.suffix_cons t q).subset sv
      by_cases e : z = t
      · subst t
        have e2 : BinomEquiv 2 p q := (two_cancel [z] [] p q).mp (by simpa using h)
        rw [ih hp hq sp sq e2]
      · obtain ⟨i, _, gap⟩ := first_mismatch e h
        have len : p.length = q.length := by simpa using length_of_two h
        have pq : (q.take i).length = (p.take i).length := by simp [len]
        have pu := List.take_prefix i p
        have qv := List.take_prefix i q
        have hz : z = a ∨ z = b := by simpa using su List.mem_cons_self
        rcases hz with rfl | rfl
        · have := bal b z ab.symm _ _ (qv.isInfix.trans hq) (pu.isInfix.trans hp)
            (swap_support (List.Subset.trans qv.subset sq))
            (swap_support (List.Subset.trans pu.subset sp)) pq
          omega
        · have := bal a z ab _ _ (qv.isInfix.trans hq) (pu.isInfix.trans hp)
            (List.Subset.trans qv.subset sq) (List.Subset.trans pu.subset sp) pq
          omega

theorem binary_supported_ar {Δ : Nat → Fin d} {a b : Fin d} (ab : a ≠ b)
    {u v : List (Fin d)} (hu : IsARFactor Δ u) (hv : IsARFactor Δ v)
    (su : u ⊆ [a, b]) (sv : v ⊆ [a, b]) (h : BinomEquiv 2 u v) : u = v := by
  obtain ⟨m, hm, hn⟩ := common_prefix_level hu hv
  exact binary_factor_separation (binaryBalanced_compose _ _) ab hm hn su sv h

theorem lrr_binary (Δ : Nat → Fin 2) (u v : List (Fin 2)) (hu : IsARFactor Δ u)
    (hv : IsARFactor Δ v) (h : BinomEquiv 2 u v) : u = v := by
  have all (w : List (Fin 2)) : w ⊆ [0, 1] := by
    intro c _
    have : c.val = 0 ∨ c.val = 1 := by omega
    rcases this with e | e
    · simp [show c = 0 from Fin.ext e]
    · simp [show c = 1 from Fin.ext e]
  exact binary_supported_ar (a := 0) (b := 1) (by decide) hu hv (all _) (all _) h

end ArnouxRauzy
