import ArnouxRauzy.Strict
import ArnouxRauzy.Moments
import Mathlib.Data.List.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

set_option linter.style.header false

/-! Cyclic factors in a language with at most one left-special word at each length. -/

namespace ArnouxRauzy

variable {d : Nat}

/-- Occurrences starting in one period. Only block lengths up to the period are used. -/
def cyclicCount (w t : List (Fin d)) : Nat :=
  ∑ i ∈ Finset.range w.length, if (w.rotate i).take t.length = t then 1 else 0

/-- All phases of this finite word occur in the language. -/
def AllRotations (L : List (Fin d) → Prop) (w : List (Fin d)) : Prop :=
  ∀ i : Nat, L (w.rotate i)

private theorem cyclic_single (w : List (Fin d)) (a : Fin d) :
    cyclicCount w [a] = wordBinom w [a] := by
  have first (l : List (Fin d)) : l.take 1 = [a] ↔ l.head? = some a := by cases l <;> simp
  unfold cyclicCount
  have e : (∑ i ∈ Finset.range w.length, if (w.rotate i).take [a].length = [a] then 1 else 0) =
      ∑ i ∈ Finset.range w.length, if w[i]? = some a then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    change (if (w.rotate i).take 1 = [a] then 1 else 0) = _
    simp only [first, List.head?_rotate (Finset.mem_range.mp hi)]
  rw [e]
  clear e
  induction w with
  | nil => simp [wordBinom]
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp [wordBinom] at ih ⊢
    omega

private theorem cyclic_row (w t : List (Fin d)) (lt : t.length < w.length) :
    ∑ b, cyclicCount w (t ++ [b]) = cyclicCount w t := by
  unfold cyclicCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let z := w.rotate i
  have hz : t.length < z.length := by simpa [z] using lt
  have take : z.take (t.length + 1) = z.take t.length ++ [z[t.length]] :=
    (List.take_concat_get' z t.length hz).symm
  simp only [List.length_append, List.length_singleton]
  change (∑ b, if z.take (t.length + 1) = t ++ [b] then 1 else 0) = _
  rw [take]
  change (∑ b, if z.take t.length ++ [z[t.length]] = t ++ [b] then 1 else 0) =
    if z.take t.length = t then 1 else 0
  have iff (b : Fin d) : z.take t.length ++ [z[t.length]] = t ++ [b] ↔
      z.take t.length = t ∧ z[t.length] = b := by
    constructor
    · intro eq
      obtain ⟨a, b⟩ := List.append_inj eq (by simp [hz.le])
      exact ⟨a, List.cons.inj b |>.1⟩
    · rintro ⟨eq, eq'⟩
      rw [eq, eq']
  simp only [iff]
  by_cases h : z.take t.length = t <;> simp [h]

private theorem cyclic_col (w t : List (Fin d)) (lt : t.length < w.length) :
    ∑ b, cyclicCount w (b :: t) = cyclicCount w t := by
  unfold cyclicCount
  rw [Finset.sum_comm]
  let f := fun i : Nat ↦ if (w.rotate i).take t.length = t then 1 else 0
  have shift : ∑ i ∈ Finset.range w.length, f (i + 1) = ∑ i ∈ Finset.range w.length, f i := by
    have e : f w.length = f 0 := by simp [f]
    have h := (Finset.sum_range_succ' f w.length).symm.trans (Finset.sum_range_succ f w.length)
    omega
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) shift
  dsimp only [f]
  rw [← List.rotate_rotate w i 1]
  -- Expose the next cyclic position by moving the first letter to the end.
  cases e : w.rotate i with
  | nil => have := List.length_rotate w i; simp [e] at this; omega
  | cons a s =>
    have le : t.length ≤ s.length := by
      have h := List.length_rotate w i
      rw [e] at h
      simp at h
      omega
    by_cases h : s.take t.length = t <;> simp [List.take_append_of_le_length le, h]

/-- A balanced assignment of values to edges is determined by its values on letters.
    The upper cutoff permits cyclic samples from a single finite word. -/
private theorem propagate {G : Type*} [AddCommGroup G] {L : List (Fin d) → Prop}
    (special : AtMostOneLeftSpecial L) (N : Nat) (F : List (Fin d) → G)
    (row : ∀ t, t.length < N → ∑ a, F (t ++ [a]) = F t)
    (col : ∀ t, t.length < N → ∑ a, F (a :: t) = F t)
    (support : ∀ t, t.length ≤ N → ¬ L t → F t = 0)
    (single : ∀ a, F [a] = 0) (k : Nat) (pos : 0 < k) (cap : k ≤ N) :
    ∀ t, t.length = k → F t = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro t e
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp e
      exact single a
    | succ k =>
      obtain ⟨l, unique⟩ := special (k + 1)
      have prev := ih (by omega) (by omega)
      have regular (a : Fin d) (s : List (Fin d)) (len : s.length = k + 1) (ne : s ≠ l) :
          F (a :: s) = 0 := by
        by_cases ok : L (a :: s)
        · have total := (col s (by omega)).trans (prev s len)
          rw [Finset.sum_eq_single a] at total
          · exact total
          · intro b _ diff
            apply support _ (by simp [len]; omega)
            exact fun hb ↦ ne (unique s len b a diff hb ok)
          · simp
        · exact support _ (by simp [len]; omega) ok
      intro t len
      obtain ⟨p, a, eq⟩ : ∃ p a, t = p ++ [a] := by
        rcases List.eq_nil_or_concat t with e | ⟨p, a, e⟩
        · simp [e] at len
        · exact ⟨p,a,by simpa using e⟩
      subst t
      cases p with
      | nil => simp at len
      | cons x s =>
        have ls : s.length = k := by simp at len; omega
        change F (x :: (s ++ [a])) = 0
        by_cases e : s ++ [a] = l
        · have total := (row (x :: s) (by simp [ls]; omega)).trans (prev (x :: s) (by simp [ls]))
          rw [Finset.sum_eq_single a] at total
          · exact total
          · intro b _ diff
            exact regular x (s ++ [b]) (by simp [ls]) (by simp [← e, diff])
          · simp
        · exact regular x (s ++ [a]) (by simp [ls]) e

private theorem cyclic_support {L : List (Fin d) → Prop}
    (closed : ∀ {x y}, x <+: y → L y → L x) {u : List (Fin d)} (adm : AllRotations L u)
    {t : List (Fin d)} (missing : ¬ L t) : cyclicCount u t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have ne : (u.rotate i).take t.length ≠ t :=
    fun e ↦ missing (e ▸ closed (List.take_prefix _ _) (adm i))
  simp [ne]

theorem cyclic_counts_of_parikh {L : List (Fin d) → Prop} (special : AtMostOneLeftSpecial L)
    (closed : ∀ {x y}, x <+: y → L y → L x) {u v : List (Fin d)}
    (hu : AllRotations L u) (hv : AllRotations L v)
    (h : ∀ a, wordBinom u [a] = wordBinom v [a])
    (t : List (Fin d)) (ne : t ≠ []) (le : t.length ≤ u.length) :
    cyclicCount u t = cyclicCount v t := by
  have len : u.length = v.length := by simp only [length_eq_sum, h]
  let F := fun z ↦ (cyclicCount u z : ℤ) - cyclicCount v z
  have zero := propagate special u.length F (fun z lt ↦ by
    simp [F, Finset.sum_sub_distrib, ← Nat.cast_sum, cyclic_row _ _ lt, cyclic_row _ _ (len ▸ lt)])
    (fun z lt ↦ by
    simp [F, Finset.sum_sub_distrib, ← Nat.cast_sum, cyclic_col _ _ lt, cyclic_col _ _ (len ▸ lt)])
    (fun z _ miss ↦ by simp [F, cyclic_support closed hu miss, cyclic_support closed hv miss])
    (fun a ↦ by simp [F, cyclic_single, h]) t.length (List.length_pos_of_ne_nil ne) le t rfl
  exact_mod_cast sub_eq_zero.mp zero

private theorem cyclic_dvd {L : List (Fin d) → Prop} (special : AtMostOneLeftSpecial L)
    (closed : ∀ {x y}, x <+: y → L y → L x) {u : List (Fin d)} (hu : AllRotations L u) (k : Nat)
    (h : ∀ a, u.length ∣ k * wordBinom u [a]) (t : List (Fin d)) (ne : t ≠ [])
    (le : t.length ≤ u.length) : u.length ∣ k * cyclicCount u t := by
  let F := fun z ↦ (k : ZMod u.length) * (cyclicCount u z : ZMod u.length)
  have zero := propagate special u.length F (fun z lt ↦ by
    simp [F, ← Finset.mul_sum, ← Nat.cast_sum, cyclic_row _ _ lt])
    (fun z lt ↦ by simp [F, ← Finset.mul_sum, ← Nat.cast_sum, cyclic_col _ _ lt])
    (fun z _ miss ↦ by simp [F, cyclic_support closed hu miss])
    (fun a ↦ by simpa [F, cyclic_single] using (ZMod.natCast_eq_zero_iff _ _).mpr (h a))
    t.length (List.length_pos_of_ne_nil ne) le t rfl
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [F] using zero)

private theorem multiples_count (p m : Nat) (pos : 0 < p) :
    ∑ i ∈ Finset.range (p * m), (if p ∣ i then 1 else 0 : Nat) = m := by
  have block : ∑ i ∈ Finset.range p, (if p ∣ i then 1 else 0 : Nat) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi ne
      have lt := Finset.mem_range.mp hi
      have miss : ¬ p ∣ i := fun h ↦ ne (Nat.eq_zero_of_dvd_of_lt h lt)
      simp [miss]
    · simp [pos]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simpa [Nat.dvd_add_right (dvd_mul_right p m)] using congrArg (m + ·) block

private theorem rotate_of_phase_dvd {w : List (Fin d)} (ne : w ≠ []) (k : Nat)
    (phase : w.length ∣ k * cyclicCount w w) : w.rotate k = w := by
  let shift := fun v : List (Fin d) ↦ v.rotate 1
  let p := Function.minimalPeriod shift w
  have iter (i : Nat) : shift^[i] w = w.rotate i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih]; exact List.rotate_rotate w i 1
  have iff (i : Nat) : w.rotate i = w ↔ p ∣ i := by
    rw [← iter]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  obtain ⟨m, hm⟩ := (iff w.length).mp (List.rotate_length w)
  have pos := List.length_pos_of_ne_nil ne
  have pp : 0 < p := Nat.pos_of_mul_pos_right (hm ▸ pos)
  have mm : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ pos)
  have count : cyclicCount w w = m := by
    unfold cyclicCount
    have take (i : Nat) : (w.rotate i).take w.length = w.rotate i :=
      List.take_of_length_le (by simp)
    simp only [take, iff]
    rw [hm]
    exact multiples_count p m pp
  rw [count, hm] at phase
  exact (iff k).mpr ((Nat.dvd_of_mul_dvd_mul_right mm phase))

private theorem phase_exists {u v : List (Fin d)} (len : u.length = v.length) (ne : v ≠ [])
    (ct : cyclicCount u v = cyclicCount v v) : ∃ i, i < u.length ∧ u.rotate i = v := by
  have self : 0 < cyclicCount v v := by
    unfold cyclicCount
    have member : 0 ∈ Finset.range v.length := Finset.mem_range.mpr (List.length_pos_of_ne_nil ne)
    have h := Finset.single_le_sum (f := fun i ↦ if (v.rotate i).take v.length = v then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) member
    simpa using h
  by_contra! none
  have zero : cyclicCount u v = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have t : (u.rotate i).take v.length = u.rotate i := List.take_of_length_le (by simp [len])
    simp [t, none i (Finset.mem_range.mp hi)]
  omega

/-- Within a common one-left-special language, counts and position sums recover a
    word whenever all rotations of both candidates are admissible. -/
theorem cyclic_factor_separation {L : List (Fin d) → Prop} (special : AtMostOneLeftSpecial L)
    (closed : ∀ {x y}, x <+: y → L y → L x) {u v : List (Fin d)}
    (hu : AllRotations L u) (hv : AllRotations L v) (h : PosSumEquiv u v) : u = v := by
  have len : u.length = v.length := by simp only [length_eq_sum, h.1]
  by_cases ne : v = []
  · simp [ne] at len
    simp [len, ne]
  have un : u ≠ [] := by intro e; simp [e] at len; exact ne (List.length_eq_zero_iff.mp len.symm)
  have same := cyclic_counts_of_parikh special closed hu hv h.1 v ne len.ge
  obtain ⟨k, lt, rot⟩ := phase_exists len ne same
  let x := u.take k
  let y := u.drop k
  have eu : x ++ y = u := List.take_append_drop k u
  have ev : y ++ x = v := by simpa [x, y, List.rotate_eq_drop_append_take lt.le] using rot
  have lx : x.length = k := by simp [x, lt.le]
  have alen := congrArg List.length eu
  simp only [List.length_append] at alen
  have dv (b : Fin d) : u.length ∣ k * wordBinom u [b] := by
    refine ⟨wordBinom x [b], ?_⟩
    have e := h.2 b
    rw [← eu, ← ev, positionSum_append, positionSum_append] at e
    have prod : x.length * wordBinom y [b] = y.length * wordBinom x [b] := by omega
    rw [← eu, single_append, ← lx, List.length_append, Nat.mul_add, Nat.add_mul, prod]
  exact (rotate_of_phase_dvd un k (cyclic_dvd special closed hu k dv u un le_rfl)).symm.trans rot

theorem rotations_of_square {Δ : Nat → Fin d} {u : List (Fin d)} (h : IsARFactor Δ (u ++ u)) :
    AllRotations (IsARFactor Δ) u := by
  obtain ⟨m, hm⟩ := h
  intro i
  have e := List.take_append_drop (i % u.length) u
  have sub : u.rotate i <:+: u ++ u := by
    rw [List.rotate_eq_drop_append_take_mod]
    exact ⟨u.take (i % u.length), u.drop (i % u.length), by
      calc
        _ = (u.take (i % u.length) ++ u.drop (i % u.length)) ++
            (u.take (i % u.length) ++ u.drop (i % u.length)) := by simp only [List.append_assoc]
        _ = _ := by rw [e]⟩
  exact ⟨m, sub.trans hm⟩

/-- Every pair of square roots in a valid AR language, over any alphabet and at any length. -/
theorem square_root_separation {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    {u v : List (Fin d)} (hu : IsARFactor Δ (u ++ u)) (hv : IsARFactor Δ (v ++ v))
    (h : PosSumEquiv u v) : u = v :=
  cyclic_factor_separation (strict_at_most_one (sadic_strict_left hd valid))
    (fun pref ⟨m, hm⟩ ↦ ⟨m, pref.isInfix.trans hm⟩)
    (rotations_of_square hu) (rotations_of_square hv) h

/-- Every directive prefix word occurs twice consecutively in its own valid language. -/
theorem arPrefix_square {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ) (k : Nat) :
    IsARFactor Δ (arPrefix Δ k ++ arPrefix Δ k) := by
  have h := central_all_left hd (valid_shift valid k) 1 (Δ k)
  have hh : IsARFactor (fun i ↦ Δ (k + i)) ([Δ k] ++ [Δ k]) := by simpa [central] using h
  unfold arPrefix
  rw [← compose_append_word]
  exact lift_tail_factor (Δ := Δ) k hh

end ArnouxRauzy
