import ArnouxRauzy.Solution

set_option linter.style.header false

/-! Descent across a whole constant run and periodic realization of finite obstructions. -/

namespace ArnouxRauzy

variable {d : Nat}

private theorem morph_replicate_self (a : Fin d) (n : Nat) :
    arMorph a (List.replicate n a) = List.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

private theorem run_fixed (a : Fin d) (k n : Nat) :
    arCompose (List.replicate k a) (List.replicate n a) = List.replicate n a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ (n := k), arCompose, ih, morph_replicate_self]

private theorem is_pad_power (a : Fin d) {p : List (Fin d)} (h : p = [] ∨ p = [a]) :
    p = List.replicate p.length a ∧ p.length ≤ 1 := by
  rcases h with rfl | rfl <;> simp

theorem parse_constant_run (a : Fin d) (k : Nat) {w u : List (Fin d)}
    (hu : u <:+: arCompose (List.replicate k a) w) :
    ∃ x, x <:+: w ∧ ∃ l r : Nat, l ≤ k ∧ r ≤ k ∧
      List.replicate l a ++ u = arCompose (List.replicate k a) x ++ List.replicate r a := by
  induction k generalizing u with
  | zero => exact ⟨u, hu, 0, 0, le_rfl, le_rfl, by simp [arCompose]⟩
  | succ k ih =>
    rw [List.replicate_succ, arCompose] at hu
    obtain ⟨y, hy, ey⟩ := parse_factor a hu
    obtain ⟨x, hx, l, r, hl, hr, ex⟩ := ih hy
    obtain ⟨lp, ll⟩ := is_pad_power a (leftPad_cases a u)
    obtain ⟨rp, rr⟩ := is_pad_power a (rightPad_cases a u)
    refine ⟨x, hx, l + (leftPad a u).length, r + (rightPad a u).length, by omega, by omega, ?_⟩
    have image := congrArg (arMorph a) ex
    simp only [arMorph_append, morph_replicate_self] at image
    rw [List.replicate_succ (n := k), arCompose, List.replicate_add, List.replicate_add,
      ← lp, ← rp, List.append_assoc, ey, ← List.append_assoc, image, List.append_assoc]

/-- The two endpoints may cut at different depths in the run. -/
theorem run_ancestral_iff (a : Fin d) (k l₁ r₁ l₂ r₂ : Nat) {u v x y : List (Fin d)}
    (ex : List.replicate l₁ a ++ u = arCompose (List.replicate k a) x ++ List.replicate r₁ a)
    (ey : List.replicate l₂ a ++ v = arCompose (List.replicate k a) y ++ List.replicate r₂ a) :
    BinomEquiv 2 (List.replicate l₂ a ++ x ++ List.replicate r₁ a)
      (List.replicate l₁ a ++ y ++ List.replicate r₂ a) ↔ BinomEquiv 2 u v := by
  rw [← two_compose_iff (List.replicate k a)]
  simp only [compose_append_word, run_fixed, List.append_assoc, ← ex, ← ey]
  rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, ← List.replicate_add,
    Nat.add_comm l₂ l₁]
  simpa only [List.append_nil] using two_cancel (List.replicate (l₁ + l₂) a) [] u v

/-- Pulling one foreign letter back through a run of length k costs k center letters. -/
theorem foreign_letter_run (a b : Fin d) (ne : a ≠ b) (k : Nat) :
    arCompose (List.replicate k b) [a] = List.replicate k b ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change arMorph b (arCompose (List.replicate k b) [a]) = List.replicate (k + 1) b ++ [a]
    rw [ih, arMorph_append, morph_replicate_self, List.replicate_succ']
    simp [ne, List.append_assoc]

/-- A valid directive can be replaced by a purely periodic one on any given finite prefix. -/
theorem periodic_realization {Δ : Nat → Fin d} (valid : ValidDirective Δ) (k : Nat) :
    ∃ Γ : Nat → Fin d, ValidDirective Γ ∧ (∃ T > 0, ∀ i, Γ (i + T) = Γ i) ∧
      arPrefix Γ k = arPrefix Δ k := by
  choose hit bound found using fun c ↦ valid c k
  let T := k + 1 + ∑ c, hit c
  have lt : k < T := by dsimp [T]; omega
  have small c : hit c < T := by
    have le := Finset.single_le_sum (f := hit) (fun i _ ↦ Nat.zero_le (hit i)) (Finset.mem_univ c)
    dsimp [T]
    omega
  let Γ := fun i ↦ Δ (i % T)
  refine ⟨Γ, ?_, ⟨T, by omega, fun i ↦ by simp [Γ]⟩, ?_⟩
  · intro c N
    have le : N ≤ T * N := by simpa using Nat.mul_le_mul_right N (show 1 ≤ T by omega)
    exact ⟨T * N + hit c, by omega, by simp [Γ, Nat.add_mod, Nat.mod_eq_of_lt (small c), found]⟩
  · have eq : (List.range k).map Γ = (List.range k).map Δ := by
      apply List.map_congr_left
      intro i hi
      simp [Γ, Nat.mod_eq_of_lt (lt_trans (List.mem_range.mp hi) lt)]
    simp [arPrefix, eq, Γ, Nat.mod_eq_of_lt lt]

theorem lrr_iff_purely_periodic : LRRConjecture ↔
    ∀ d, 2 ≤ d → ∀ Δ : Nat → Fin d, ValidDirective Δ → (∃ T > 0, ∀ i, Δ (i + T) = Δ i) →
    ∀ u v, IsARFactor Δ u → IsARFactor Δ v → BinomEquiv 2 u v → u = v := by
  constructor
  · exact fun h d hd Δ val _ ↦ h d hd Δ val
  · intro periodic d hd Δ val u v hu hv h
    obtain ⟨m, hm, hn⟩ := common_prefix_level hu hv
    obtain ⟨Γ, vg, pg, eq⟩ := periodic_realization val m
    exact periodic d hd Γ vg pg u v ⟨m, eq ▸ hm⟩ ⟨m, eq ▸ hn⟩ h

end ArnouxRauzy
