import AharoniBerger.FiveModel
import AharoniBerger.FourMixed

namespace AharoniBerger.FiveRealize

open FiveModel

abbrev eqs [DecidableEq α] (f : Fin s → α) (g : Fin t → α) : Rel s t :=
  fun i j => decide (f i = g j)

private theorem bi_eqs [DecidableEq α] (f : Fin s → α) (g : Fin t → α)
    (hf : ∀ a b, a ≠ b → f a ≠ f b) (hg : ∀ a b, a ≠ b → g a ≠ g b) :
    Bi (eqs f g) := by
  constructor <;> intro i j k h pair <;> simp only [eqs, decide_eq_true_eq] at pair
  · exact hg j k h (pair.1.symm.trans pair.2)
  · exact hf j k h (pair.1.trans pair.2.symm)

private theorem tri_eqs [DecidableEq α] (f : Fin s → α) (g : Fin t → α) (h : Fin w → α) :
    Tri (eqs f g) (eqs f h) (eqs g h) := by
  intro i j k
  simp only [eqs, decide_eq_true_eq]
  constructor
  · intro e; rw [e]
  · intro e; simp only [e, @eq_comm _ (h k) (g j)]

def incidence [DecidableEq α] (a b c : Fin 4 → α) (d : Fin 5 → α) : Inc :=
  ⟨eqs a b, eqs a c, eqs a d, eqs b c, eqs b d, eqs c d⟩

theorem valid [DecidableEq α] (a b c : Fin 4 → α) (d : Fin 5 → α)
    (ha : ∀ i j, i ≠ j → a i ≠ a j) (hb : ∀ i j, i ≠ j → b i ≠ b j)
    (hc : ∀ i j, i ≠ j → c i ≠ c j) (hd : ∀ i j, i ≠ j → d i ≠ d j) :
    Valid (incidence a b c d) :=
  ⟨bi_eqs _ _ ha hb, bi_eqs _ _ ha hc, bi_eqs _ _ ha hd, bi_eqs _ _ hb hc,
   bi_eqs _ _ hb hd, bi_eqs _ _ hc hd, tri_eqs _ _ _, tri_eqs _ _ _, tri_eqs _ _ _, tri_eqs _ _ _⟩

/-- A failed four-row selection forces at least one collision in every tuple. -/
theorem blocked_of_bad {a b c : Fin 4 → Fin L × Fin R} {d : Fin 5 → Fin L × Fin R}
    (bad : ¬ ∃ i j k t, FourMixed.Apart (a i) (b j) ∧ FourMixed.Apart (a i) (c k) ∧
      FourMixed.Apart (a i) (d t) ∧ FourMixed.Apart (b j) (c k) ∧
      FourMixed.Apart (b j) (d t) ∧ FourMixed.Apart (c k) (d t)) :
    Blocked (incidence (fun i => (a i).1) (fun i => (b i).1) (fun i => (c i).1) (fun i => (d i).1))
      (incidence (fun i => (a i).2) (fun i => (b i).2) (fun i => (c i).2) (fun i => (d i).2)) := by
  intro i j k t
  simp only [incidence, eqs, decide_eq_true_eq]
  apply Classical.byContradiction
  intro h
  simp only [not_or] at h
  exact bad ⟨i,j,k,t,by grind only⟩

end AharoniBerger.FiveRealize
