import Std

namespace ListEdgeKn.Solution

/-- Label the perfect matchings of a one-factorization by their colors. -/
structure FactorColoring (n : Nat) where
  color : Fin n → Fin n → Fin (n-1)
  symm : ∀ u v, color u v = color v u
  proper : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → color u v ≠ color u w

private theorem distinct_colors {n} (F : FactorColoring n) (u : Fin n) (vs : List (Fin n))
    (hn : vs.Nodup) (hu : u ∉ vs) : (vs.map (F.color u)).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (List.nodup_cons.mp hn).2 (by grind)⟩
    rintro ⟨w, hw, he⟩
    exact F.proper u w v (by grind) (by grind) (by grind) he

/-- A nonidentity vertex automorphism of a one-factorization fixes at most half
the vertices. Colors may be permuted arbitrarily along with the vertices. -/
theorem fixed_vertices_bound {n} (F : FactorColoring n) (π : Fin n → Fin n)
    (inj : ∀ a b, π a = π b → a = b) (σ : Fin (n-1) → Fin (n-1))
    (equiv : ∀ u v, u ≠ v → F.color (π u) (π v) = σ (F.color u v))
    (u : Fin n) (moved : π u ≠ u) (fixed : List (Fin n)) (hn : fixed.Nodup)
    (hf : ∀ v ∈ fixed, π v = v) : 2 * fixed.length + (if π (π u) = u then 0 else 1) ≤ n := by
  cases fixed with
  | nil => have := u.isLt; simp; split <;> omega
  | cons v vs =>
    have hv := hf v (by simp)
    have hu : u ∉ v :: vs := fun h => moved (hf u h)
    have n1 := distinct_colors F v vs (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hn).1
    have n2 := distinct_colors F u (v :: vs) hn hu
    have nd : ((vs.map (F.color v)) ++ ((v :: vs).map (F.color u))).Nodup := by
      rw [List.Nodup, List.pairwise_append]
      refine ⟨n1, n2, ?_⟩
      intro a ha b hb
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      have hfix := equiv v s (by grind)
      rw [hv, hf s (by simp [hs])] at hfix
      have hmov := equiv u t (by grind)
      have htfix := hf t ht
      rw [htfix] at hmov
      intro h
      have he : F.color t (π u) = F.color t u := by
        rw [F.symm t (π u), F.symm t u, hmov, ← h, ← hfix]
      apply F.proper t (π u) u _ _ moved he
      · intro hh; have := inj t u (htfix.trans hh); grind
      · grind
    let palette := (vs.map (F.color v)) ++ ((v :: vs).map (F.color u))
    have palette_len : palette.length = vs.length + (vs.length + 1) := by simp [palette]
    have cap {cs : List (Fin (n-1))} (h : cs.Nodup) : cs.length ≤ n-1 := by
      simpa using h.length_le_of_subset (l₂ := List.finRange (n-1)) (fun _ _ => List.mem_finRange _)
    have hpos := u.isLt
    by_cases invol : π (π u) = u
    · have bound := cap (cs := palette) nd
      rw [palette_len] at bound
      simp [invol]; omega
    · have never_fixed : σ (F.color u (π u)) ≠ F.color u (π u) := by
        rw [← equiv u (π u) (Ne.symm moved), F.symm u (π u)]
        apply F.proper
        · exact fun h => moved (inj _ _ h.symm)
        · exact moved
        · exact invol
      have extra : F.color u (π u) ∉ palette := by
        intro hm
        rcases List.mem_append.mp hm with ha | hb
        · obtain ⟨s,hs,he⟩ := List.mem_map.mp ha
          apply never_fixed
          rw [← he, ← equiv v s (by grind), hv, hf s (by simp [hs])]
        · obtain ⟨t,ht,he⟩ := List.mem_map.mp hb
          have hne : t ≠ π u := by
            intro hh
            have ht' := hf t ht
            rw [hh] at ht'
            exact moved (inj _ _ ht')
          exact F.proper u t (π u) (by grind) (Ne.symm moved) hne he
      have bound := cap ((List.nodup_cons).mpr ⟨extra, nd⟩)
      simp only [List.length_cons, palette_len] at bound
      simp [invol]; omega

/-- Adjoining an outside element to a closed subset of a finite Latin square
at least doubles its size. This controls the rooted stabilizer chain. -/
theorem closed_set_doubles {α : Type} [DecidableEq α] (op : α → α → α)
    (row : ∀ a b c, op a b = op a c → b = c)
    (col : ∀ a b c, op b a = op c a → b = c)
    (S T : List α) (nd : S.Nodup) (sub : S ⊆ T)
    (hs : ∀ a ∈ S, ∀ b ∈ S, op a b ∈ S)
    (ht : ∀ a ∈ T, ∀ b ∈ T, op a b ∈ T)
    (x : α) (outside : x ∉ S) (inside : x ∈ T) : 2 * S.length ≤ T.length := by
  have copies : (S ++ S.map (op x)).Nodup := by
    rw [List.Nodup, List.pairwise_append, List.pairwise_map]
    refine ⟨nd, nd.imp (fun {a b} h he => h (row x a b he)), ?_⟩
    intro a ha b hb he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have nd' : ((x :: S).map (fun z => op z y)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact ((List.nodup_cons.mpr ⟨outside, nd⟩) : (x :: S).Nodup).imp
        (fun {u v} hn heq => hn (col y u v heq))
    have bound := nd'.length_le_of_subset (l₂ := S) (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      rcases List.mem_cons.mp hw with rfl | hm
      · exact he ▸ ha
      · exact hs w hm y hy)
    simp at bound
    omega
  have bound := copies.length_le_of_subset (l₂ := T) (by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact sub h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact ht x inside w (sub hw))
  simp at bound
  omega

end ListEdgeKn.Solution
