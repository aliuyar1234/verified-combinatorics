import ArnouxRauzy.Extensions
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.style.header false

/-! Letter positions, moving windows, and two-colorings of aligned mismatches. -/

namespace ArnouxRauzy

variable {d : Nat}

/-- Counts and sums of zero-based positions, separately for each letter. -/
def PosSumEquiv (u v : List (Fin d)) : Prop :=
  (∀ b, wordBinom u [b] = wordBinom v [b]) ∧
  (∀ b, positionSum b 0 u = positionSum b 0 v)

theorem posSum_of_two {u v : List (Fin d)} (h : BinomEquiv 2 u v) : PosSumEquiv u v :=
  ⟨(two_iff.mp h).1, positions_of_two h⟩

theorem positionSum_append (u v : List (Fin d)) (b : Fin d) :
    positionSum b 0 (u ++ v) = positionSum b 0 u + positionSum b 0 v +
      u.length * wordBinom v [b] := by
  simp [positionSum_formula, pair_append, Finset.sum_add_distrib, ← Finset.sum_mul, ← length_eq_sum]

theorem window_displacement {u v r s : List (Fin d)} (bridge : u ++ s = r ++ v)
    (parikh : ∀ b, wordBinom u [b] = wordBinom v [b]) :
    (∀ b, wordBinom r [b] = wordBinom s [b]) ∧
    (∀ b, positionSum b 0 u + positionSum b 0 s + u.length * wordBinom r [b] =
      positionSum b 0 r + positionSum b 0 v + r.length * wordBinom u [b]) ∧
    (∀ a b, wordBinom u [a, b] + wordBinom s [a, b] + wordBinom u [a] * wordBinom r [b] =
      wordBinom r [a, b] + wordBinom v [a, b] + wordBinom r [a] * wordBinom u [b]) := by
  have counts b : wordBinom r [b] = wordBinom s [b] := by
    have e := congrArg (wordBinom · [b]) bridge
    simp only [single_append, parikh] at e
    omega
  refine ⟨counts, fun b ↦ ?_, fun a b ↦ ?_⟩
  · simpa only [positionSum_append, counts, parikh] using congrArg (positionSum b 0) bridge
  · simpa only [pair_append, counts, parikh] using congrArg (wordBinom · [a, b]) bridge

/-- The graph with one edge for each aligned pair of different letters admits this coloring. -/
def CrossesCut (color : Fin d → Bool) (u v : List (Fin d)) : Prop :=
  List.Forall₂ (fun i j ↦ i = j ∨ color i ≠ color j) u v

private def cutCount (color : Fin d → Bool) (w : List (Fin d)) := (w.map color).count true

private theorem cut_cons (color : Fin d → Bool) (i : Fin d) (u : List (Fin d)) :
    cutCount color (i :: u) = (if color i then 1 else 0) + cutCount color u := by
  cases e : color i <;> simp [cutCount, e, Nat.add_comm]

private theorem cut_append (color : Fin d → Bool) (u v : List (Fin d)) :
    cutCount color (u ++ v) = cutCount color u + cutCount color v := by simp [cutCount]

private theorem cut_symm {color : Fin d → Bool} {u v : List (Fin d)} (h : CrossesCut color u v) :
    CrossesCut color v u := by
  induction h with
  | nil => exact .nil
  | cons rel _ ih => exact .cons (rel.imp Eq.symm Ne.symm) ih

/-- When all mismatches cross one cut, the number of letters on one side differs by at most one. -/
theorem cut_balance (ds : List (Fin d)) (seed : Fin d) (color : Fin d → Bool)
    {u v : List (Fin d)} (hu : u <:+: arCompose ds [seed]) (hv : v <:+: arCompose ds [seed])
    (compat : CrossesCut color u v) : (u.map color).count true ≤ (v.map color).count true + 1 := by
  change cutCount color u ≤ cutCount color v + 1
  induction n : u.length using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    cases compat with
    | nil => simp [cutCount]
    | @cons i j u v rel tail =>
      have us := (List.suffix_cons i u).isInfix.trans hu
      have vs := (List.suffix_cons j v).isInfix.trans hv
      by_cases eq : i = j
      · have bound := ih u.length (by simp at n; omega) us vs tail rfl
        simp only [cut_cons, eq]
        omega
      have diff := rel.resolve_left eq
      rcases first_difference tail.length_eq with e | ⟨t, k, p, l, q, kl, eu, ev⟩
      · rw [e, cut_cons, cut_cons]
        split <;> split <;> omega
      · subst u v
        have rest := List.forall₂_drop t.length tail
        simp only [List.drop_left] at rest
        obtain ⟨klrel, pq⟩ := List.forall₂_cons.mp rest
        have klcolor := klrel.resolve_left kl
        have up : i :: t ++ [k] <:+: arCompose ds [seed] :=
          (show i :: t ++ [k] <:+: i :: (t ++ k :: p) from ⟨[], p, by simp⟩).trans hu
        have vp : j :: t ++ [l] <:+: arCompose ds [seed] :=
          (show j :: t ++ [l] <:+: j :: (t ++ l :: q) from ⟨[], q, by simp⟩).trans hv
        have cross := (extension_crossing ds seed eq kl up vp).1
        have swap : color i = color l ∧ color j = color k := by
          have flip {x y z : Bool} (h₁ : x ≠ y) (h₂ : x ≠ z) : y = z := by
            cases x <;> cases y <;> cases z <;> simp_all
          rcases cross with rfl | rfl
          · exact ⟨rfl, flip diff klcolor.symm⟩
          · exact ⟨flip diff.symm klcolor, rfl⟩
        have sub {i k : Fin d} {p : List (Fin d)} : p <:+: i :: (t ++ k :: p) :=
          ⟨i :: t ++ [k], [], by simp⟩
        have bound := ih p.length (by simp at n; omega) (sub.trans hu) (sub.trans hv) pq rfl
        simp only [cut_cons, cut_append, swap.1, swap.2]
        omega

private theorem prefix_moment (b : Fin d) (w : List (Fin d)) :
    (∑ i ∈ Finset.range (w.length + 1), wordBinom (w.take i) [b]) + positionSum b 0 w =
      w.length * wordBinom w [b] := by
  induction w with
  | nil => simp [wordBinom, positionSum]
  | cons a w ih =>
    have pos : positionSum b 0 (a :: w) = positionSum b 0 w + wordBinom w [b] := by
      simp [positionSum, positionSum_formula, Nat.add_comm]
    rw [pos, List.length_cons, Finset.sum_range_succ']
    by_cases e : a = b <;>
      simp [e, wordBinom, Finset.sum_add_distrib, Nat.add_mul, Nat.mul_add] at * <;> omega

private theorem cut_sum (color : Fin d → Bool) (w : List (Fin d)) :
    cutCount color w = ∑ b ∈ Finset.univ.filter (fun c ↦ color c = true), wordBinom w [b] := by
  induction w with
  | nil => simp [cutCount, wordBinom]
  | cons a w ih =>
    cases e : color a <;>
      simp [cut_cons, wordBinom, Finset.sum_add_distrib, ih, e]

private theorem cut_mass {u v : List (Fin d)} (h : PosSumEquiv u v) (color : Fin d → Bool) :
    ∑ i ∈ Finset.range (u.length + 1), cutCount color (u.take i) =
      ∑ i ∈ Finset.range (v.length + 1), cutCount color (v.take i) := by
  have len : u.length = v.length := by simp only [length_eq_sum, h.1]
  simp only [cut_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (v.length + 1))]
  apply Finset.sum_congr rfl
  intro b _
  have e := prefix_moment b u
  have f := prefix_moment b v
  rw [h.2, len, h.1] at e
  rw [len]
  omega

private theorem pos_cons_cancel {a : Fin d} {u v : List (Fin d)}
    (h : PosSumEquiv (a :: u) (a :: v)) :
    PosSumEquiv u v := by
  have count b : wordBinom u [b] = wordBinom v [b] := by
    simpa only [wordBinom, Nat.add_left_cancel_iff] using h.1 b
  refine ⟨count, fun b ↦ ?_⟩
  have e := h.2 b
  simp only [positionSum, positionSum_formula, Nat.zero_mul, Nat.zero_add, Nat.one_mul, count]
    at e ⊢
  omega

/-- Position sums distinguish every two-colorable aligned mismatch graph at every length. -/
theorem bipartite_mismatch_separation {Δ : Nat → Fin d} {u v : List (Fin d)}
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v) (color : Fin d → Bool)
    (compat : CrossesCut color u v) (h : PosSumEquiv u v) : u = v := by
  obtain ⟨m, us, vs⟩ := common_prefix_level hu hv
  clear hu hv
  induction compat with
  | nil => rfl
  | @cons i j u v rel tail ih =>
    have pu := (List.suffix_cons i u).isInfix.trans us
    have pv := (List.suffix_cons j v).isInfix.trans vs
    by_cases eq : i = j
    · subst j
      rw [ih (pos_cons_cancel h) pu pv]
    have diff := rel.resolve_left eq
    let χ := fun b ↦ color b == color i
    have ci : χ i = true := by simp [χ]
    have cj : χ j = false := by simp [χ, Ne.symm diff]
    have ct : CrossesCut χ u v := tail.imp (by
      intro a b rel
      rcases rel with e | de
      · exact .inl e
      · right
        cases ea : color a <;> cases eb : color b <;> cases ei : color i <;> simp_all [χ])
    have len := tail.length_eq
    have mass := cut_mass h χ
    simp only [List.length_cons, ← len] at mass
    apply False.elim
    apply (ne_of_gt (Finset.sum_lt_sum (f := fun k ↦ cutCount χ ((j :: v).take k))
      (g := fun k ↦ cutCount χ ((i :: u).take k)) ?_ ?_)) mass
    · intro k _
      cases k with
      | zero => rfl
      | succ k =>
        have bound := cut_balance _ _ χ ((List.take_prefix k v).isInfix.trans pv)
          ((List.take_prefix k u).isInfix.trans pu) (List.forall₂_take k (cut_symm ct))
        change cutCount χ (j :: v.take k) ≤ cutCount χ (i :: u.take k)
        simpa [cut_cons, ci, cj, cutCount, Nat.add_comm] using bound
    · exact ⟨1, Finset.mem_range.mpr (by omega), by simp [cutCount, ci, cj]⟩

/-- A ternary collision must mismatch in each of the three unordered letter pairs. -/
theorem ternary_collision_every_pair {Δ : Nat → Fin 3} {u v : List (Fin 3)}
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v) (h : PosSumEquiv u v) (diff : u ≠ v)
    (a b : Fin 3) (ab : a ≠ b) : (a, b) ∈ u.zip v ∨ (b, a) ∈ u.zip v := by
  by_contra! miss
  let color := fun i : Fin 3 ↦ decide (i = a ∨ i = b)
  apply diff (bipartite_mismatch_separation hu hv color ?_ h)
  apply List.forall₂_iff_zip.mpr
  refine ⟨by simp only [length_eq_sum, h.1], ?_⟩
  intro i j pair
  have decideCut : ∀ a b i j : Fin 3, a ≠ b → (i, j) ≠ (a, b) → (i, j) ≠ (b, a) →
      i = j ∨ decide (i = a ∨ i = b) ≠ decide (j = a ∨ j = b) := by decide
  exact decideCut a b i j ab (fun e ↦ miss.1 (e ▸ pair)) (fun e ↦ miss.2 (e ▸ pair))

end ArnouxRauzy
