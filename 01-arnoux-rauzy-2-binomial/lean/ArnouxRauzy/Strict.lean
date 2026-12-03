import ArnouxRauzy.Solution

set_option linter.style.header false

/-! Special factors in the strict combinatorial definition of the S-adic language. -/

namespace ArnouxRauzy

variable {d : Nat}

def StrictExtensions (L : List (Fin d) → Prop) : Prop :=
  ∀ n, ∃ t : List (Fin d), t.length = n ∧ L t ∧ (∀ a, L (a :: t)) ∧
    ∀ u : List (Fin d), u.length = n → ∀ i j : Fin d, i ≠ j → L (i :: u) → L (j :: u) → u = t

/-- At each length all left-special factors coincide. The candidate need not be special. -/
def AtMostOneLeftSpecial (L : List (Fin d) → Prop) : Prop :=
  ∀ n, ∃ t : List (Fin d), ∀ u : List (Fin d), u.length = n →
    ∀ i j : Fin d, i ≠ j → L (i :: u) → L (j :: u) → u = t

theorem strict_at_most_one {L : List (Fin d) → Prop} (h : StrictExtensions L) :
    AtMostOneLeftSpecial L := by
  intro n
  obtain ⟨l, _, _, _, unique⟩ := h n
  exact ⟨l, unique⟩

/-- Every factor with two distinct extensions is fully special and unique at its length,
    in each direction. -/
def IsStrictCombinatorialAR (w : Nat → Fin d) : Prop :=
  (∀ u, IsWordFactor w u → IsWordFactor w u.reverse) ∧
    StrictExtensions (IsWordFactor w) ∧ StrictExtensions (fun u ↦ IsWordFactor w u.reverse)

private theorem marker_prefix (a : Fin d) {x y : List (Fin d)} (h : x <+: y) :
    arMorph a x ++ [a] <+: arMorph a y ++ [a] := by
  obtain ⟨s, rfl⟩ := h
  rw [arMorph_append, List.append_assoc, List.prefix_append_right_inj]
  cases s with
  | nil => simp
  | cons b s => by_cases e : b = a <;> simp [e]

theorem left_special_prefix (ds : List (Fin d)) (seed : Fin d) {u : List (Fin d)} {i j : Fin d}
    (ne : i ≠ j) (hi : i :: u <:+: arCompose ds [seed]) (hj : j :: u <:+: arCompose ds [seed]) :
    u <+: central ds := by
  induction ds generalizing u with
  | nil =>
    have h := hi.length_le
    simp only [arCompose, List.length_cons, List.length_nil] at h
    have := List.length_eq_zero_iff.mp (show u.length = 0 by omega)
    simp [this, central]
  | cons a ds ih =>
    cases u with
    | nil => simp
    | cons b t =>
      have neighbor {c : Fin d} (h : c :: b :: t <:+: arMorph a (arCompose ds [seed])) :
          c = a ∨ b = a :=
        morph_neighbor a c b ((List.infix_append_left (l₁ := [c, b]) (l₂ := t)).trans h)
      have ba : b = a := by have := neighbor hi; have := neighbor hj; grind
      subst b
      obtain ⟨x, _, e⟩ := parse_factor a ((List.suffix_cons i (a :: t)).isInfix.trans hi)
      have ex : a :: t = arMorph a x ++ rightPad a (a :: t) := by simpa [leftPad] using e
      have lift {c : Fin d} (h : c :: a :: t <:+: arMorph a (arCompose ds [seed])) :
          c :: x <:+: arCompose ds [seed] := by
        obtain ⟨y, hy, ey⟩ := parse_factor a h
        have rhs : rightPad a (c :: a :: t) = rightPad a (a :: t) := by
          cases t <;> simp [rightPad, List.getLast?_cons]
        have blocks : leftPad a (c :: a :: t) ++ (c :: a :: t) =
            arMorph a (c :: x) ++ rightPad a (a :: t) := by
          by_cases e : c = a <;> simp [leftPad, e, ← ex]
        rw [rhs, blocks] at ey
        exact (morph_injective a (List.append_cancel_right ey)) ▸ hy
      have pref := ih (lift hi) (lift hj)
      rw [ex, central]
      rcases rightPad_cases a (a :: t) with pad | pad
      · rw [pad, List.append_nil]
        exact (arMorph_prefix a pref).trans (List.prefix_append _ _)
      · rw [pad]
        exact marker_prefix a pref

private theorem central_mono (Δ : Nat → Fin d) {i j : Nat} (h : i ≤ j) :
    central ((List.range i).map Δ) <+: central ((List.range j).map Δ) := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    apply ih.trans
    rw [List.range_succ, List.map_append, List.map_singleton, central_snoc, central_conjugacy]
    exact List.prefix_append _ _

private theorem marked_tail_factor {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    {x : List (Fin d)} (hx : IsARFactor (fun i ↦ Δ (1 + i)) x) :
    IsARFactor Δ (arMorph (Δ 0) x ++ [Δ 0]) := by
  obtain ⟨a, ha⟩ := arFactor_extend_right hd (valid_shift valid 1) hx
  obtain ⟨m, hm⟩ := lift_tail_factor (Δ := Δ) 1 ha
  change arMorph (Δ 0) (x ++ [a]) <:+: _ at hm
  rw [arMorph_append] at hm
  have pref : [Δ 0] <+: arMorph (Δ 0) [a] := by by_cases e : a = Δ 0 <;> simp [e]
  exact ⟨m, ((List.prefix_append_right_inj _).mpr pref).isInfix.trans hm⟩

theorem central_all_left {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    (k : Nat) (b : Fin d) : IsARFactor Δ (b :: central ((List.range k).map Δ)) := by
  induction k generalizing Δ with
  | zero =>
    obtain ⟨j, _, e⟩ := valid b 0
    have last : (arPrefix Δ j).getLast? = some b := by simp [arPrefix, last_compose, e]
    obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨j, hs ▸ List.infix_append_right⟩
  | succ k ih =>
    let Γ := fun i ↦ Δ (1 + i)
    obtain ⟨j, hj⟩ := marked_tail_factor hd valid (ih (Δ := Γ) (valid_shift valid 1))
    have consEq : (List.range (k + 1)).map Δ = Δ 0 :: (List.range k).map Γ := by
      simp [List.range_succ_eq_map, Γ, Function.comp_def, Nat.add_comm]
    refine ⟨j, ?_⟩
    rw [consEq, central]
    by_cases e : b = Δ 0
    · simpa [e] using hj
    · simp only [arMorph_cons, e, ↓reduceIte, List.cons_append, List.nil_append] at hj
      exact (List.suffix_cons _ _).isInfix.trans hj

theorem sadic_strict_left {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ) :
    StrictExtensions (IsARFactor Δ) := by
  intro n
  let P := central ((List.range n).map Δ)
  have bound : n ≤ P.length := by simpa [P] using central_length_ge ((List.range n).map Δ)
  have ext (a : Fin d) : IsARFactor Δ (a :: P.take n) := by
    obtain ⟨m, h⟩ := central_all_left hd valid n a
    exact ⟨m, ((List.prefix_cons_inj a).mpr (List.take_prefix n P)).isInfix.trans h⟩
  obtain ⟨m, hm⟩ := ext (Δ 0)
  refine ⟨P.take n, by simp [bound], ⟨m, (List.suffix_cons _ _).isInfix.trans hm⟩, ext, ?_⟩
  intro u len i j ne hu hv
  obtain ⟨k, h₁, h₂⟩ := common_prefix_level hu hv
  have up := left_special_prefix _ _ ne h₁ h₂
  have all := up.trans (central_mono Δ (show k ≤ n + k by omega))
  have tp := (List.take_prefix n P).trans (central_mono Δ (show n ≤ n + k by omega))
  have pref := List.prefix_of_prefix_length_le all tp (by simp [len, bound])
  exact pref.eq_of_length (by simp [len, bound])

theorem sadic_strict_combinatorial {Δ w : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    (language : ∀ u, IsWordFactor w u ↔ IsARFactor Δ u) : IsStrictCombinatorialAR w := by
  have rev (u : List (Fin d)) : IsARFactor Δ u.reverse ↔ IsARFactor Δ u :=
    ⟨fun h ↦ by simpa using arFactor_reverse hd valid h, arFactor_reverse hd valid⟩
  refine ⟨fun u hu ↦ (language _).mpr ((rev u).mpr ((language u).mp hu)), ?_, ?_⟩
  · simpa only [StrictExtensions, language] using sadic_strict_left hd valid
  · simpa only [StrictExtensions, language, rev] using sadic_strict_left hd valid

private theorem enough_central (Δ : Nat → Fin d) (k : Nat) :
    k ≤ (central ((List.range k).map Δ)).length := by
  simpa using central_length_ge ((List.range k).map Δ)

/-- The infinite word obtained by reading the nested central prefixes. -/
def standardARWord (Δ : Nat → Fin d) (i : Nat) : Fin d :=
  (central ((List.range (i + 1)).map Δ))[i]'(enough_central Δ (i + 1))

private theorem standard_letter (Δ : Nat → Fin d) (k i : Nat)
    (h : i < (central ((List.range k).map Δ)).length) :
    standardARWord Δ i = (central ((List.range k).map Δ))[i] := by
  by_cases small : i + 1 ≤ k
  · exact (central_mono Δ small).getElem (enough_central Δ (i + 1))
  · exact ((central_mono Δ (show k ≤ i + 1 by omega)).getElem h).symm

theorem standardARWord_language {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    (u : List (Fin d)) : IsWordFactor (standardARWord Δ) u ↔ IsARFactor Δ u := by
  constructor
  · rintro ⟨i, e⟩
    let k := i + u.length
    let C := central ((List.range k).map Δ)
    have cap : i + u.length ≤ C.length := enough_central Δ k
    have h : u <:+: C := by
      refine List.infix_iff_getElem?.mpr ⟨i, by omega, fun j hj ↦ ?_⟩
      have hjc : j + i < C.length := by omega
      have val := congrArg (fun z : List (Fin d) ↦ z[j]?) e
      have hit : standardARWord Δ (i + j) = u[j] := by simpa [hj] using val
      rw [List.getElem?_eq_getElem hjc, ← standard_letter, Nat.add_comm j i, hit]
    obtain ⟨m, hm⟩ := central_all_left hd valid k (Δ 0)
    exact ⟨m, (h.trans (List.suffix_cons _ _).isInfix).trans hm⟩
  · rintro ⟨m, hm⟩
    have pref : arPrefix Δ m <+: central ((List.range (m + 1)).map Δ) := by
      simp [arPrefix, List.range_succ, central_snoc]
    obtain ⟨i, cap, e⟩ := List.infix_iff_getElem?.mp (hm.trans pref.isInfix)
    refine ⟨i, List.ext_getElem (by simp) fun j _ hj ↦ ?_⟩
    have hit : j + i < (central ((List.range (m + 1)).map Δ)).length := by omega
    have eq := e j hj
    rw [List.getElem?_eq_getElem hit, ← standard_letter] at eq
    simpa [Nat.add_comm] using eq

theorem standardARWord_strict {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ) :
    IsStrictCombinatorialAR (standardARWord Δ) :=
  sadic_strict_combinatorial hd valid (standardARWord_language hd valid)

theorem alternating_markers_not_strict : ¬ IsStrictCombinatorialAR AlternatingMarkers.word := by
  intro h
  obtain ⟨l, _, _, _, uniq⟩ := h.2.2 1
  have get {p : List (Fin 3)} (len : p.length = 1) {i j : Fin 3} (ne : i ≠ j)
      (hi : IsWordFactor AlternatingMarkers.word (p ++ [i]))
      (hj : IsWordFactor AlternatingMarkers.word (p ++ [j])) : p.reverse = l := by
    apply uniq _ (by simpa using len) i j ne <;> simpa
  have e₁ := get (p := [1]) rfl (by decide : (0 : Fin 3) ≠ 2)
    AlternatingMarkers.extra_right_extensions.1 AlternatingMarkers.extra_right_extensions.2
  have e₀ := get (p := [0]) rfl (by decide : (0 : Fin 3) ≠ 1)
    ((AlternatingMarkers.in_stages _).mpr ⟨0, by decide⟩)
    ((AlternatingMarkers.in_stages _).mpr ⟨0, by decide⟩)
  exact (by decide : ([0] : List (Fin 3)).reverse ≠ [1].reverse) (e₀.trans e₁.symm)

end ArnouxRauzy
