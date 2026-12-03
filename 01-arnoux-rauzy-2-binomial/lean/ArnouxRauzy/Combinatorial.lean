import ArnouxRauzy.Algebra

/-! A counterexample to the full-extension-only predicate in Conjecture.lean. -/

namespace ArnouxRauzy
namespace AlternatingMarkers

abbrev Word := List (Fin 3)
def u : Word := [1, 0, 0, 2, 0, 0, 1]
def v : Word := [0, 1, 0, 2, 0, 1, 0]
def zeros (n : Nat) : Word := List.replicate n 0

/-- Palindromic prefixes with unbounded zero runs and alternating nonzero markers. -/
def stage : Nat → Word
  | 0 => u ++ [2] ++ v ++ [2] ++ u
  | n + 1 => stage n ++ zeros (n + 1) ++ [2] ++ zeros (n + 1) ++ stage n

private theorem stage_prefix {n m : Nat} (h : n ≤ m) : stage n <+: stage m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (by simp [stage])

private theorem stage_large (n : Nat) : n + 1 ≤ (stage n).length := by
  induction n with
  | zero => decide
  | succ n ih => simp [stage, zeros]; omega

private theorem stage_first (n : Nat) : ∃ t, stage n = 1 :: t := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih => obtain ⟨t, e⟩ := ih; simp [stage, e]

private theorem stage_pal (n : Nat) : (stage n).reverse = stage n := by
  induction n with
  | zero => decide
  | succ n ih => simp [stage, zeros, ih, List.append_assoc]

def word (i : Nat) : Fin 3 := (stage i)[i]'(stage_large i)

private theorem value (n i : Nat) (hi : i < (stage n).length) : word i = (stage n)[i] := by
  by_cases e : i ≤ n
  · exact (stage_prefix e).getElem (stage_large i)
  · exact ((stage_prefix (by omega : n ≤ i)).getElem hi).symm

private theorem factor_at (w : Nat → Fin 3) (p : Word) :
    IsWordFactor w p ↔ ∃ k, ∀ j, (h : j < p.length) → w (k + j) = p[j] := by
  constructor
  · rintro ⟨k, eq⟩
    refine ⟨k, fun j hj ↦ ?_⟩
    have h := congrArg (fun l : Word ↦ l[j]?) eq
    simpa [List.getElem?_eq_getElem, hj] using h
  · rintro ⟨k, h⟩
    exact ⟨k, List.ext_getElem (by simp) fun i _ hi ↦ by simpa using h i hi⟩

theorem in_stages (p : Word) : IsWordFactor word p ↔ ∃ n, p <:+: stage n := by
  rw [factor_at]
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k + p.length, List.infix_iff_getElem?.mpr ⟨k, ?_, ?_⟩⟩
    · have := stage_large (k + p.length); omega
    · intro j hj
      have hit : j + k < (stage (k + p.length)).length := by
        have := stage_large (k + p.length)
        omega
      rw [List.getElem?_eq_getElem hit, ← value, Nat.add_comm j k, h j hj]
  · rintro ⟨n, hn⟩
    obtain ⟨k, cap, e⟩ := List.infix_iff_getElem?.mp hn
    refine ⟨k, fun j hj ↦ ?_⟩
    have hit : j + k < (stage n).length := by omega
    have eq := e j hj
    rw [List.getElem?_eq_getElem hit, ← value] at eq
    simpa [Nat.add_comm] using eq

private theorem reverse_factor {p : Word} (h : IsWordFactor word p) :
    IsWordFactor word p.reverse := by
  obtain ⟨n, hn⟩ := (in_stages p).mp h
  exact (in_stages _).mpr ⟨n, by simpa only [stage_pal] using hn.reverse⟩

private def mark (s : Bool) : Fin 3 := if s then 1 else 2

/-- The state records the next allowed nonzero letter. -/
private def walk (s : Bool) : Word → Option Bool
  | [] => some s
  | b :: p => if b = 0 then walk s p else if b = mark s then walk (!s) p else none

private theorem walk_append (s : Bool) (p q : Word) :
    walk s (p ++ q) = (walk s p).bind (fun t ↦ walk t q) := by
  induction p generalizing s with
  | nil => rfl
  | cons b p ih =>
    have nz : mark s ≠ 0 := by cases s <;> decide
    by_cases e : b = 0 <;> by_cases k : b = mark s <;> simp [e, k, walk, ih, nz]

private theorem walk_zeros (s : Bool) (n : Nat) : walk s (zeros n) = some s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [zeros, List.replicate_succ, walk] using ih

private theorem walk_stage (n : Nat) : walk true (stage n) = some false := by
  induction n with
  | zero => decide
  | succ n ih => simp [stage, walk_append, walk_zeros, ih, walk, mark]

private theorem factor_walk {p : Word} (h : IsWordFactor word p) : ∃ s t, walk s p = some t := by
  obtain ⟨n, l, r, eq⟩ := (in_stages _).mp h
  have good := walk_stage n
  rw [← eq, walk_append, walk_append] at good
  cases el : walk true l with
  | none => simp [el] at good
  | some s =>
    cases ep : walk s p with
    | none => simp [el, ep] at good
    | some t => exact ⟨s, t, ep⟩

private theorem end_unique (p : Word) {s t s' t' : Bool}
    (h : walk s p = some t) (h' : walk s' p = some t') :
    t = t' ∨ ∀ c ∈ p, c = 0 := by
  induction p generalizing s s' with
  | nil => exact Or.inr (by simp)
  | cons b p ih =>
    by_cases e : b = 0
    · have r := ih (by simpa [walk, e] using h) (by simpa [walk, e] using h')
      rcases r with he | hz
      · exact Or.inl he
      · exact Or.inr (by simpa [e] using hz)
    · have bs : b = mark s := by by_contra f; simp [walk, e, f] at h
      have bs' : b = mark s' := by by_contra f; simp [walk, e, f] at h'
      have ss : s = s' := by cases s <;> cases s' <;> simp_all [mark]
      subst s'
      exact Or.inl (Option.some.inj (h.symm.trans h'))

private theorem before_mark {p : Word} (t : Bool) (h : IsWordFactor word (p ++ [mark t])) :
    ∃ s, walk s p = some t := by
  obtain ⟨s, stop, good⟩ := factor_walk h
  rw [walk_append] at good
  cases eq : walk s p with
  | none => simp [eq] at good
  | some r =>
    have rt : r = t := by cases t <;> cases r <;> simp_all [mark, walk]
    exact ⟨s, rt ▸ eq⟩

private theorem right_unique {p : Word} (h : ∀ b, IsWordFactor word (p ++ [b])) :
    p = zeros p.length := by
  obtain ⟨s, es⟩ := before_mark true (h _)
  obtain ⟨s', es'⟩ := before_mark false (h _)
  rcases end_unique p es es' with bad | hz
  · cases bad
  · exact List.eq_replicate_of_mem hz

private theorem extensions (n : Nat) (c : Fin 3) : IsWordFactor word (zeros n ++ [c]) := by
  apply (in_stages _).mpr
  refine ⟨n + 1, ?_⟩
  have cs : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases cs c with rfl | rfl | rfl
  · exact ⟨stage n, [2] ++ zeros (n + 1) ++ stage n,
      by simp [stage, zeros, List.replicate_succ', List.append_assoc]⟩
  · obtain ⟨t, ht⟩ := stage_first n
    exact ⟨stage n ++ zeros (n + 1) ++ [2, 0], t,
      by simp [stage, zeros, List.replicate_succ, ht, List.append_assoc]⟩
  · exact ⟨stage n ++ [0], zeros (n + 1) ++ stage n,
      by simp [stage, zeros, List.replicate_succ, List.append_assoc]⟩

private theorem left_extensions (n : Nat) (b : Fin 3) : IsWordFactor word (b :: zeros n) := by
  simpa [zeros] using reverse_factor (extensions n b)

theorem satisfies_combinatorial : IsCombinatorialAR word := by
  refine ⟨fun _ h ↦ reverse_factor h, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hz : IsWordFactor word (zeros n) := by
      obtain ⟨i, hi⟩ := (in_stages _).mp (extensions n 0)
      exact (in_stages _).mpr ⟨i, List.infix_append_left.trans hi⟩
    exact ⟨zeros n, ⟨by simp [zeros], hz, extensions n⟩,
      fun p ⟨len, _, ext⟩ ↦ len ▸ right_unique ext⟩
  · have hz : IsWordFactor word (zeros n) := by
      obtain ⟨i, hi⟩ := (in_stages _).mp (extensions n 0)
      exact (in_stages _).mpr ⟨i, List.infix_append_left.trans hi⟩
    refine ⟨zeros n, ⟨by simp [zeros], hz, left_extensions n⟩, ?_⟩
    rintro p ⟨len, _, ext⟩
    have rup (b : Fin 3) : IsWordFactor word (p.reverse ++ [b]) := by
      simpa using reverse_factor (ext b)
    have r := congrArg List.reverse (right_unique rup)
    simpa [zeros, len] using r

theorem actual_collision : IsWordFactor word u ∧ IsWordFactor word v ∧ BinomEquiv 2 u v ∧ u ≠ v :=
  ⟨(in_stages _).mpr ⟨0, by decide⟩, (in_stages _).mpr ⟨0, by decide⟩,
    two_iff.mpr (by decide), by decide⟩

/-- The one-letter factor 1 has two right extensions alongside the fully special 0. -/
theorem extra_right_extensions : IsWordFactor word [1, 0] ∧ IsWordFactor word [1, 2] :=
  ⟨(in_stages _).mpr ⟨0, by decide⟩, (in_stages _).mpr ⟨0, by decide⟩⟩

end AlternatingMarkers

/-- The frozen combinatorial predicate allows other factors with two extensions. -/
theorem lrr_comb_disproved : ¬ LRRConjectureComb := by
  intro lrr
  obtain ⟨hu, hv, h, ne⟩ := AlternatingMarkers.actual_collision
  exact ne (lrr 3 (by decide) _ AlternatingMarkers.satisfies_combinatorial _ _ hu hv h)

end ArnouxRauzy
