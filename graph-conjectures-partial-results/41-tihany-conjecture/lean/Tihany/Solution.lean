import Tihany.Antihole
import Tihany.DoubleCritical
import Tihany.Kempe
import Tihany.FourClique
import Tihany.Independence
import Tihany.TriangleChain
import Tihany.Critical
import Tihany.Defs
import Tihany.Targets

namespace Tihany.Solution

/-- Starter base case `(s, t) = (2, 2)`: every triangle-free graph with `χ(G) ≥ 3`
    contains two vertex-disjoint edges (hence splits into two 2-chromatic subgraphs). -/
theorem tihany_22 : Target_Tihany 2 2 := by
  intro n G hchi hcl
  -- If `G` had no edge, `G` would be 1-colorable, contradicting `χ ≥ 3`.
  apply Classical.byContradiction
  intro hno
  -- Suppose `G` has two vertex-disjoint edges `ab` and `cd`; then `{a,b}` and `V \ {a,b}`
  -- each contain an edge, hence each has chromatic number `≥ 2`.
  have hno_disj : ∀ a b c d : Fin n,
      G.adj a b = true → G.adj c d = true →
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a b c d hab hcd
    apply Classical.byContradiction
    intro hdisj
    have hac : a ≠ c := fun h => hdisj (Or.inl h)
    have had : a ≠ d := fun h => hdisj (Or.inr (Or.inl h))
    have hbc : b ≠ c := fun h => hdisj (Or.inr (Or.inr (Or.inl h)))
    have hbd : b ≠ d := fun h => hdisj (Or.inr (Or.inr (Or.inr h)))
    apply hno
    refine ⟨fun v => decide (v = a ∨ v = b), ?_, ?_⟩
    · intro k hk ⟨col, hcol⟩
      have h1 : k = 0 ∨ k = 1 := by omega
      have hne := hcol ⟨a, by simp⟩ ⟨b, by simp⟩ hab
      rcases h1 with rfl | rfl
      · exact Fin.elim0 (col ⟨a, by simp⟩)
      · exact hne (Subsingleton.elim _ _)
    · intro k hk ⟨col, hcol⟩
      have h1 : k = 0 ∨ k = 1 := by omega
      have hcS : (!decide (c = a ∨ c = b)) = true := by
        simp [Ne.symm hac, Ne.symm hbc]
      have hdS : (!decide (d = a ∨ d = b)) = true := by
        simp [Ne.symm had, Ne.symm hbd]
      have hne := hcol ⟨c, hcS⟩ ⟨d, hdS⟩ hcd
      rcases h1 with rfl | rfl
      · exact Fin.elim0 (col ⟨c, hcS⟩)
      · exact hne (Subsingleton.elim _ _)
  -- Since `χ(G) ≥ 3`, `G` is not 2-colorable; in particular `G` has an edge `ab`.
  have hex : ∃ a b : Fin n, G.adj a b = true := by
    apply Classical.byContradiction
    intro hnone
    apply hchi 1 (by decide)
    refine ⟨fun _ => ⟨0, by decide⟩, fun u v huv => ?_⟩
    exact False.elim (hnone ⟨u, v, huv⟩)
  rcases hex with ⟨a, b, hab⟩
  have hab_ne : a ≠ b := by
    intro h; subst h; rw [G.loopless] at hab; cases hab
  -- Every edge must meet `{a, b}`. If some edge `bc` (`c ≠ a`) and some edge `ad` (`d ≠ b`)
  -- exist, then `c = d` (by `hno_disj`) gives a triangle `a-b-c`, contradicting `CliqueAtMost 2`!
  -- Otherwise all edges meet `a` (or all meet `b`), making `G` a star, hence 2-colorable!
  by_cases hA : ∀ u v : Fin n, G.adj u v = true → u = a ∨ v = a
  · apply hchi 2 (by decide)
    refine ⟨fun v => if v = a then ⟨0, by decide⟩ else ⟨1, by decide⟩, fun u v huv => ?_⟩
    have hne : u ≠ v := by intro h; subst h; rw [G.loopless] at huv; cases huv
    rcases hA u v huv with rfl | rfl
    · simp [Ne.symm hne]
    · simp [hne]
  · by_cases hB : ∀ u v : Fin n, G.adj u v = true → u = b ∨ v = b
    · apply hchi 2 (by decide)
      refine ⟨fun v => if v = b then ⟨0, by decide⟩ else ⟨1, by decide⟩, fun u v huv => ?_⟩
      have hne : u ≠ v := by intro h; subst h; rw [G.loopless] at huv; cases huv
      rcases hB u v huv with rfl | rfl
      · simp [Ne.symm hne]
      · simp [hne]
    · -- Both a non-`a` edge and a non-`b` edge exist; since every edge meets `{a, b}`,
      -- they must be `bc` (`c ≠ a, b`) and `ad` (`d ≠ a, b`), forcing `c = d` → `K₃`!
      have h1 : ∃ u v, G.adj u v = true ∧ u ≠ a ∧ v ≠ a := by
        apply Classical.byContradiction
        intro h; exact hA (fun u v huv => by
          by_cases hu : u = a
          · exact Or.inl hu
          · by_cases hv : v = a
            · exact Or.inr hv
            · exact False.elim (h ⟨u, v, huv, hu, hv⟩))
      have h2 : ∃ u v, G.adj u v = true ∧ u ≠ b ∧ v ≠ b := by
        apply Classical.byContradiction
        intro h; exact hB (fun u v huv => by
          by_cases hu : u = b
          · exact Or.inl hu
          · by_cases hv : v = b
            · exact Or.inr hv
            · exact False.elim (h ⟨u, v, huv, hu, hv⟩))
      rcases h1 with ⟨u1, v1, h1e, hu1a, hv1a⟩
      rcases h2 with ⟨u2, v2, h2e, hu2b, hv2b⟩
      have hm1 := hno_disj a b u1 v1 hab h1e
      have hm2 := hno_disj a b u2 v2 hab h2e
      have hc : ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ G.adj b c = true := by
        rcases hm1 with h | h | h | h
        · exact False.elim (hu1a h.symm)
        · exact False.elim (hv1a h.symm)
        · subst h
          have hv1b : v1 ≠ b := by intro e; subst e; rw [G.loopless] at h1e; cases h1e
          exact ⟨v1, hv1a, hv1b, h1e⟩
        · subst h
          have hu1b : u1 ≠ b := by intro e; subst e; rw [G.loopless] at h1e; cases h1e
          exact ⟨u1, hu1a, hu1b, by rw [G.symm]; exact h1e⟩
      have hd : ∃ d : Fin n, d ≠ a ∧ d ≠ b ∧ G.adj a d = true := by
        rcases hm2 with h | h | h | h
        · subst h
          have hv2a : v2 ≠ a := by intro e; subst e; rw [G.loopless] at h2e; cases h2e
          exact ⟨v2, hv2a, hv2b, h2e⟩
        · subst h
          have hu2a : u2 ≠ a := by intro e; subst e; rw [G.loopless] at h2e; cases h2e
          exact ⟨u2, hu2a, hu2b, by rw [G.symm]; exact h2e⟩
        · exact False.elim (hu2b h.symm)
        · exact False.elim (hv2b h.symm)
      rcases hc with ⟨c, hca, hcb, hbc⟩
      rcases hd with ⟨d, hda, hdb, had⟩
      have hcd : c = d := by
        rcases hno_disj b c a d hbc had with h | h | h | h
        · exact False.elim (hab_ne h.symm)
        · exact False.elim (hdb h.symm)
        · exact False.elim (hca h)
        · exact h
      subst hcd
      -- Triangle `{a, b, c}` contradicts `CliqueAtMost 2`!
      apply hcl
      refine ⟨fun i => match i.val with | 0 => a | 1 => b | _ => c, ?_, ?_⟩
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hij rfl)
        | ⟨0, _⟩, ⟨1, _⟩ => exact hab_ne
        | ⟨0, _⟩, ⟨2, _⟩ => exact hca.symm
        | ⟨1, _⟩, ⟨0, _⟩ => exact hab_ne.symm
        | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
        | ⟨1, _⟩, ⟨2, _⟩ => exact hcb.symm
        | ⟨2, _⟩, ⟨0, _⟩ => exact hca
        | ⟨2, _⟩, ⟨1, _⟩ => exact hcb
        | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hij rfl)
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hij rfl)
        | ⟨0, _⟩, ⟨1, _⟩ => exact hab
        | ⟨0, _⟩, ⟨2, _⟩ => exact had
        | ⟨1, _⟩, ⟨0, _⟩ => rw [G.symm]; exact hab
        | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
        | ⟨1, _⟩, ⟨2, _⟩ => exact hbc
        | ⟨2, _⟩, ⟨0, _⟩ => rw [G.symm]; exact had
        | ⟨2, _⟩, ⟨1, _⟩ => rw [G.symm]; exact hbc
        | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hij rfl)

/-- The unrestricted (4,4) question is equivalent to its exact
    seven-chromatic, four-clique-free case. -/
theorem tihany_44_reduction : Target_Tihany_44 ↔
    ∀ n (G : FinGraph n), G.ChromaticAtLeast 7 → G.HasColoring 7 →
      (¬G.HasClique 4) → G.IsTihanySplittable 4 4 := by
  constructor
  · intro target n G h _ free
    exact target n G h (fun big => free (smaller_clique (by decide : 4≤7) big))
  · intro residual n G h cap
    by_cases cl : G.HasClique 4
    · exact tihany_44_withK4 n G h cap cl
    by_cases col : G.HasColoring 7
    · exact residual n G h col cl
    · apply split_with_extra_color G 3 4
      intro c hc
      by_cases lt : c<7
      · exact h c lt
      · simpa [show c=7 by omega] using col

/-- The unrestricted (3,6) question is equivalent to the exact
    eight-chromatic case with clique number four or five. -/
theorem tihany_36_reduction : Target_Tihany_36 ↔
    ∀ n (G : FinGraph n), G.ChromaticAtLeast 8 → G.HasColoring 8 →
      G.HasClique 4 → (¬G.HasClique 6) → G.IsTihanySplittable 3 6 := by
  constructor
  · intro target n G h _ _ free
    exact target n G h (fun big => free (smaller_clique (by decide : 6≤8) big))
  · intro residual n G h cap
    by_cases cl : G.HasClique 6
    · exact tihany_36_withK6 G h cap cl
    by_cases small : G.HasClique 4
    · by_cases col : G.HasColoring 8
      · exact residual n G h col small cl
      · apply split_with_extra_color G 2 6
        intro c hc
        by_cases lt : c<8
        · exact h c lt
        · simpa [show c=8 by omega] using col
    · exact k4_free_split_three G 4 small h

/-- Both the wheel and the seven-antihole exclusions are hereditary. -/
theorem tihany_44_local_reduction : Target_Tihany_44 ↔
    ∀ n (G : FinGraph n), G.ChromaticAtLeast 7 → G.HasColoring 7 →
      (∀ v, G.HasColoringOn (G.adj v) 2) →
      (¬ ∃ f : Fin 7 → Fin n, (∀ i j, f i=f j → i=j) ∧
        ∀ i j, G.adj (f i) (f j) = sevenAntiholeEdge i j) →
      G.IsTihanySplittable 4 4 := by
  constructor
  · intro target n G h _ localBip _
    apply target n G h
    intro big
    obtain ⟨f,_,cl⟩ := smaller_clique (by decide : 4≤7) big
    obtain ⟨paint,ok⟩ := localBip (f 0)
    let c (i : Fin 3) := paint ⟨f i.succ,cl 0 i.succ (Fin.ne_of_lt (Fin.succ_pos i))⟩
    have count := fin_injection_bound c (fun i j ne => ok _ _ (cl i.succ j.succ
      (fun eq => ne (Fin.succ_inj.mp eq))))
    omega
  · intro residual
    apply tihany_44_reduction.mpr
    intro n G h col free
    have cap : G.CliqueAtMost 6 := fun big => free (smaller_clique (by decide : 4≤7) big)
    apply Classical.byContradiction
    intro no
    have loc := locally_bipartite_of_tihany_44_counterexample G h cap no
    exact no (residual n G h col loc (fun ⟨f,_,edges⟩ =>
      no (split_of_seven_antihole G 2 h loc f edges)))

end Tihany.Solution
