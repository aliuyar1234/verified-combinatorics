import ErdosGyarfas.Local

namespace ErdosGyarfas.Claw

open Local
variable {n : Nat} {G : FinGraph n}

theorem commonUnique (hc : ¬G.HasCycleOfLen 4) {u v a b : Fin n}
    (huv : u ≠ v) (ua : Edge G u a) (va : Edge G v a)
    (ub : Edge G u b) (vb : Edge G v b) : a = b := by
  apply Classical.byContradiction
  intro hab
  exact hc (cycle4 u a v b (distinct ua) huv (distinct ub) (distinct va).symm
    hab (distinct vb) ua (reverse va) vb (reverse ub))

theorem triple (cf : G.IsClawFree) {v a b c : Fin n}
    (va : Edge G v a) (vb : Edge G v b) (vc : Edge G v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Edge G a b ∨ Edge G a c ∨ Edge G b c := by
  apply Classical.byContradiction
  intro hn
  simp only [not_or] at hn
  obtain ⟨nab, nac, nbc⟩ := hn
  have ab0 : G.adj a b = false := Bool.eq_false_iff.mpr nab
  have ac0 : G.adj a c = false := Bool.eq_false_iff.mpr nac
  have bc0 : G.adj b c = false := Bool.eq_false_iff.mpr nbc
  have ba0 := (G.symm b a).trans ab0
  have ca0 := (G.symm c a).trans ac0
  have cb0 := (G.symm c b).trans bc0
  let f : Fin 3 → Fin n := fun i => ([a,b,c] : List _).get i
  apply cf
  refine ⟨v, f, ?_, ?_, ?_⟩
  · simp [Fin.forall_fin_succ, f, ab, ac, bc]
  · simpa [Fin.forall_fin_succ, f] using And.intro va (And.intro vb vc)
  · simp [Fin.forall_fin_succ, f, *, G.loopless]

/-- The edges inside a neighborhood form a matching. -/
theorem mateUnique (hc : ¬G.HasCycleOfLen 4) {v a b c : Fin n}
    (va : Edge G v a) (vb : Edge G v b) (vc : Edge G v c)
    (ab : Edge G a b) (ac : Edge G a c) : b = c :=
  commonUnique hc (distinct va) vb ab vc ac

private theorem noFiveWithPair {v a b c d e : Fin n}
    (hc : ¬G.HasCycleOfLen 4) (cf : G.IsClawFree)
    (va : Edge G v a) (vb : Edge G v b) (vc : Edge G v c)
    (vd : Edge G v d) (ve : Edge G v e) (ab : Edge G a b)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : False := by
  have away {x : Fin n} (vx : Edge G v x) (hbx : b ≠ x) : ¬Edge G a x :=
    fun ax => hbx (mateUnique hc va vb vx ab ax)
  have cd := (triple cf va vc vd hac had hcd).resolve_left (away vc hbc)
  have ce := (triple cf va vc ve hac hae hce).resolve_left (away vc hbc)
  exact hde (mateUnique hc vc vd ve (cd.resolve_left (away vd hbd))
    (ce.resolve_left (away ve hbe)))

theorem maxDegreeFour (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) :
    G.MaxDegAtMost 4 := by
  intro v
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨a, va, _⟩ := neighborOutside (G := G) v []
    (by simp only [List.length_nil]; omega)
  obtain ⟨b, vb, skipb⟩ := neighborOutside (G := G) v [a]
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hab : a ≠ b := fun he => skipb (by rw [← he]; simp)
  obtain ⟨c, vc, skipc⟩ := neighborOutside (G := G) v [a, b]
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hac : a ≠ c := fun he => skipc (by rw [← he]; simp)
  have hbc : b ≠ c := fun he => skipc (by rw [← he]; simp)
  obtain ⟨d, vd, skipd⟩ := neighborOutside (G := G) v [a, b, c]
    (by simp only [List.length_cons, List.length_nil]; omega)
  have had : a ≠ d := fun he => skipd (by rw [← he]; simp)
  have hbd : b ≠ d := fun he => skipd (by rw [← he]; simp)
  have hcd : c ≠ d := fun he => skipd (by rw [← he]; simp)
  obtain ⟨e, ve, skipe⟩ := neighborOutside (G := G) v [a, b, c, d]
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hae : a ≠ e := fun he => skipe (by rw [← he]; simp)
  have hbe : b ≠ e := fun he => skipe (by rw [← he]; simp)
  have hce : c ≠ e := fun he => skipe (by rw [← he]; simp)
  have hde : d ≠ e := fun he => skipe (by rw [← he]; simp)
  rcases triple cf va vb vc hab hac hbc with ab | ac | bc
  · apply noFiveWithPair hc cf va vb vc vd ve ab <;> first | assumption | (apply Ne.symm; assumption)
  · apply noFiveWithPair hc cf va vc vb vd ve ac <;> first | assumption | (apply Ne.symm; assumption)
  · apply noFiveWithPair hc cf vb vc va vd ve bc <;> first | assumption | (apply Ne.symm; assumption)

theorem fourRegular (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4)
    (md : G.MinDegAtLeast 4) (v : Fin n) : G.deg v = 4 :=
  Nat.le_antisymm (maxDegreeFour cf hc v) (md v)

end ErdosGyarfas.Claw
