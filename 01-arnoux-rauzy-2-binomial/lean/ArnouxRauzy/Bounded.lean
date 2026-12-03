import ArnouxRauzy.Cover
import Mathlib.Tactic.IntervalCases

/-! A kernel-evaluated finite-cover certificate for every ternary directive. -/

namespace ArnouxRauzy

private abbrev TWord := List (Fin 3)

private def windows (n : Nat) (w : TWord) : List TWord :=
  (List.range (w.length + 1-n)).map fun i ↦ (w.drop i).take n

private theorem in_windows {u w : TWord} (h : u <:+: w) : u ∈ windows u.length w := by
  obtain ⟨p, s, rfl⟩ := h
  apply List.mem_map.mpr
  exact ⟨p.length, List.mem_range.mpr (by simp only [List.length_append]; omega), by simp⟩

private def palette : List (Fin 3) := [0, 1, 2]

private theorem mem_palette (c : Fin 3) : c ∈ palette := by decide +revert

private def candidates (n : Nat) (ds : TWord) : List TWord :=
  (palette.flatMap fun b ↦ windows n (arCompose ds [b] ++ central ds)).eraseDups

-- The final letter count and position sum are redundant at a fixed length.
private def key (w : TWord) : Nat × Nat × Nat × Nat :=
  (wordBinom w [0], wordBinom w [1], positionSum 0 0 w, positionSum 1 0 w)

private theorem key_eq {u v : TWord} (h : BinomEquiv 2 u v) : key u = key v := by
  simp only [key, (two_iff.mp h).1, positions_of_two h]

private theorem injective_on_table {xs : List TWord} (distinct : (xs.map key).Nodup)
    {u v : TWord} (hu : u ∈ xs) (hv : v ∈ xs) (eq : key u = key v) : u = v := by
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hv
  have si : i < (xs.map key).length := by simpa using hi
  have sj : j < (xs.map key).length := by simpa using hj
  have same : (xs.map key)[i] = (xs.map key)[j] := by simpa [ei, ej] using eq
  have ij := (distinct.getElem_inj (hi := si) (hj := sj)).mp same
  subst j
  exact ei.symm.trans ej

private def checkTree (n : Nat) : Nat → TWord → Bool
  | 0, ds => decide (n ≤ (central ds).length + 1) && decide (((candidates n ds).map key).Nodup)
  | fuel + 1, ds =>
    if n ≤ (central ds).length + 1 then decide (((candidates n ds).map key).Nodup)
    else palette.all fun b ↦ checkTree n fuel (ds ++ [b])

private theorem check_sound (Δ : Nat → Fin 3) {u v : TWord} (hu : IsARFactor Δ u)
    (hv : IsARFactor Δ v) (h : BinomEquiv 2 u v) (ne : u ≠ []) (fuel k : Nat)
    (pass : checkTree u.length fuel ((List.range k).map Δ) = true) : u = v := by
  have len := length_of_two h
  have vne : v ≠ [] := by intro e; rw [e] at len; exact ne (List.length_eq_zero_iff.mp len)
  have leaf (j : Nat) (cap : u.length ≤ (central ((List.range j).map Δ)).length + 1)
      (ok : ((candidates u.length ((List.range j).map Δ)).map key).Nodup) : u = v := by
    let ds := (List.range j).map Δ
    have mem {w : TWord} (hw : IsARFactor Δ w) (nw : w ≠ []) (lw : w.length = u.length) :
        w ∈ candidates u.length ds := by
      obtain ⟨b, hb⟩ := directive_cover j nw (by rw [lw]; exact cap) hw
      apply List.mem_eraseDups.mpr
      exact List.mem_flatMap.mpr ⟨b, mem_palette b, lw ▸ in_windows hb⟩
    exact injective_on_table ok (mem hu ne rfl) (mem hv vne len.symm) (key_eq h)
  induction fuel generalizing k with
  | zero =>
    obtain ⟨cap, ok⟩ := Bool.and_eq_true_iff.mp pass
    exact leaf k (of_decide_eq_true cap) (of_decide_eq_true ok)
  | succ fuel ih =>
    let ds := (List.range k).map Δ
    by_cases cap : u.length ≤ (central ds).length + 1
    · exact leaf k cap (of_decide_eq_true (by simpa [checkTree, ds, cap] using pass))
    · have all : palette.all (fun b ↦ checkTree u.length fuel (ds ++ [b])) = true := by
        simpa only [checkTree,
          show ¬u.length ≤ (central ((List.range k).map Δ)).length + 1 from cap,
          ↓reduceIte] using pass
      have next := List.all_eq_true.mp all (Δ k) (mem_palette _)
      apply ih (k + 1)
      simpa [List.range_succ, ds] using next

private theorem next_checks {n f : Nat} {ds : TWord} (openNode : ¬ n ≤ (central ds).length + 1)
    (h0 : checkTree n f (ds ++ [0]) = true) (h1 : checkTree n f (ds ++ [1]) = true)
    (h2 : checkTree n f (ds ++ [2]) = true) : checkTree n (f + 1) ds = true := by
  simp [checkTree, openNode, palette, h0, h1, h2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- This closed proof splits the finite directive tree and kernel-checks each leaf separately.
private theorem certificate (n : Nat) (hn : n ≤ 10) : checkTree n n [] = true := by
  interval_cases n
  all_goals
    repeat' (apply next_checks; decide)
  all_goals decide +kernel

/-- All ternary directives, all factor lengths up to ten. The closed certificate
    above reduces in the Lean kernel. -/
theorem ternary_through_ten (Δ : Nat → Fin 3) {u v : List (Fin 3)} (cap : u.length ≤ 10)
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v) (h : BinomEquiv 2 u v) : u = v := by
  by_cases ne : u = []
  · rw [ne]
    have len := length_of_two h
    exact (List.length_eq_zero_iff.mp (by simpa [ne] using len.symm)).symm
  · exact check_sound Δ hu hv h ne u.length 0 (certificate _ cap)

end ArnouxRauzy
