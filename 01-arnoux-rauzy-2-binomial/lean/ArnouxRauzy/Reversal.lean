import ArnouxRauzy.Cuts

/-! Palindromic prefixes and reversal closure for the finite-prefix definition of AR factors. -/

namespace ArnouxRauzy

variable {d : Nat}

theorem compose_append_word (ds : List (Fin d)) (x y : List (Fin d)) :
    arCompose ds (x ++ y) = arCompose ds x ++ arCompose ds y := by
  induction ds with
  | nil => rfl
  | cons a ds ih => simp [arCompose, ih, arMorph_append]

theorem morph_reverse (a : Fin d) (w : List (Fin d)) :
    arMorph a w.reverse ++ [a] = a :: (arMorph a w).reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases hb : b = a <;> simp [hb, arMorph_append, List.append_assoc] <;>
      simpa [hb, List.append_assoc] using congrArg (· ++ (if b = a then [a] else [b, a])) ih

/-- The iterated palindromic prefix, expressed using left morphisms. -/
def central : List (Fin d) → List (Fin d)
  | [] => []
  | a :: ds => arMorph a (central ds) ++ [a]

theorem central_palindrome (ds : List (Fin d)) : (central ds).reverse = central ds := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simpa only [central, List.reverse_append, List.reverse_singleton, List.singleton_append, ih]
      using (morph_reverse a (central ds)).symm

theorem central_snoc (ds : List (Fin d)) (c : Fin d) :
    central (ds ++ [c]) = arCompose ds [c] ++ central ds := by
  induction ds with
  | nil => rfl
  | cons a ds ih => simp [central, arCompose, ih, arMorph_append]

theorem arPrefix_split (Δ : Nat → Fin d) (m k : Nat) :
    arPrefix Δ (m + k) = arCompose ((List.range m).map Δ) (arPrefix (fun i ↦ Δ (m + i)) k) := by
  simp [arPrefix, List.range_add, arCompose_append, Function.comp_def]

theorem valid_shift {Δ : Nat → Fin d} (hv : ValidDirective Δ) (k : Nat) :
    ValidDirective (fun i ↦ Δ (k + i)) := by
  intro c N
  obtain ⟨j, hj, hc⟩ := hv c (k + N)
  exact ⟨j-k, by omega, by simpa only [Nat.add_sub_of_le (show k ≤ j by omega)] using hc⟩

theorem last_morph (a : Fin d) (w : List (Fin d)) :
    (arMorph a w).getLast? = w.getLast? := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases hb : b = a <;> simp [hb, List.getLast?_cons, ih]

theorem last_compose (ds : List (Fin d)) (w : List (Fin d)) :
    (arCompose ds w).getLast? = w.getLast? := by
  induction ds with
  | nil => rfl
  | cons a ds ih => simpa only [arCompose, last_morph] using ih

theorem arPrefix_strict_extension {Δ : Nat → Fin d} (hd : 2 ≤ d) (hv : ValidDirective Δ) (i : Nat) :
    ∃ j s, s ≠ [] ∧ arPrefix Δ j = arPrefix Δ i ++ s := by
  let b0 : Fin d := ⟨0, by omega⟩
  let b1 : Fin d := ⟨1, by omega⟩
  have hb : b0 ≠ b1 := by intro h; have := congrArg Fin.val h; simp [b0, b1] at this
  obtain ⟨c, hc⟩ : ∃ c, c ≠ Δ i := by
    by_cases h : b0 = Δ i
    · exact ⟨b1, fun e ↦ hb (h.trans e.symm)⟩
    · exact ⟨b0, h⟩
  obtain ⟨j, hj, hjc⟩ := hv c i
  obtain ⟨s, hs⟩ := arPrefix_mono Δ hj
  refine ⟨j, s, ?_, hs.symm⟩
  intro he
  have eq := congrArg List.getLast? hs
  simp only [he, List.append_nil, arPrefix, last_compose, List.getLast?_singleton,
    Option.some.injEq] at eq
  exact hc (hjc.symm.trans eq.symm)

private theorem central_in_language {Δ : Nat → Fin d} (hd : 2 ≤ d) (hv : ValidDirective Δ)
    (m : Nat) : ∃ j, central ((List.range m).map Δ) <+: arPrefix Δ j := by
  induction m generalizing Δ with
  | zero => exact ⟨0, by simp [central]⟩
  | succ m ih =>
    let tailD := fun i ↦ Δ (1 + i)
    obtain ⟨j, hp⟩ := ih (valid_shift hv 1)
    obtain ⟨k, s, hs, hk⟩ := arPrefix_strict_extension hd (valid_shift hv 1) j
    obtain ⟨t, ht⟩ := hp
    have hn : t ++ s ≠ [] := by simp [hs]
    obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil hn
    have e : arPrefix tailD k = central ((List.range m).map tailD) ++ b :: bs := by
      rw [← he, ← List.append_assoc, ht]
      exact hk
    have one : [Δ 0] <+: arMorph (Δ 0) (b :: bs) := by
      by_cases h : b = Δ 0 <;> simp [h]
    refine ⟨1 + k, ?_⟩
    have out := (List.prefix_append_right_inj
      (arMorph (Δ 0) (central ((List.range m).map tailD)))).mpr one
    rw [arPrefix_split Δ 1 k]
    simp only [List.range_one, List.map_singleton, arCompose]
    change central ((List.range (m + 1)).map Δ) <+: arMorph (Δ 0) (arPrefix tailD k)
    rw [e, arMorph_append, List.range_succ_eq_map]
    simpa [central, tailD, Function.comp_def, Nat.add_comm] using out

theorem arFactor_reverse {Δ : Nat → Fin d} (hd : 2 ≤ d) (hv : ValidDirective Δ)
    {u : List (Fin d)} (hu : IsARFactor Δ u) : IsARFactor Δ u.reverse := by
  obtain ⟨m, hm⟩ := hu
  have hp : arPrefix Δ m <+: central ((List.range (m + 1)).map Δ) := by
    simp [List.range_succ, central_snoc, arPrefix]
  obtain ⟨j, hj⟩ := central_in_language hd hv (m + 1)
  have h := (hm.trans hp.isInfix).reverse
  rw [central_palindrome] at h
  exact ⟨j, h.trans hj.isInfix⟩

end ArnouxRauzy
