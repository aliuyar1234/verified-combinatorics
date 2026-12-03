import ReedTriangleFree.Targets

namespace ReedTriangleFree
namespace FinGraph

variable {n : Nat} (G : FinGraph n) {C : Type} [DecidableEq C]

/-- Number of neighbors of a vertex assigned a given color. -/
def neighborsIn (s : Fin n → C) (v : Fin n) (c : C) : Nat :=
  (List.finRange n).countP fun w => G.adj v w && decide (s w = c)

private def energy (toll : Fin n → C → Nat) (s : Fin n → C) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => toll v (s v) + vs.countP (fun w => G.adj v w && decide (s w = s v)) +
      energy toll s vs

private theorem energy_perm (toll : Fin n → C → Nat) (s : Fin n → C)
    {xs ys : List (Fin n)} (h : xs.Perm ys) :
    G.energy toll s xs = G.energy toll s ys := by
  induction h with
  | nil => rfl
  | cons v hp ih => simp only [energy, hp.countP_eq, ih]
  | swap x y l =>
    simp only [energy, List.countP_cons, G.symm y x, eq_comm (a := s y) (b := s x)]
    omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem energy_congr (toll : Fin n → C → Nat) (s t : Fin n → C)
    (xs : List (Fin n)) (h : ∀ u ∈ xs, s u = t u) :
    G.energy toll s xs = G.energy toll t xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht : ∀ u ∈ vs, s u = t u := fun u hu => h u (by simp [hu])
    simp only [energy, hv, ih ht]
    congr 2
    exact List.countP_congr fun u hu => by rw [ht u hu]

theorem minimize {A : Type} (f : A → Nat) (x : A) : ∃ y, ∀ z, f y ≤ f z := by
  classical
  by_cases h : ∃ z, f z < f x
  · obtain ⟨z, hz⟩ := h
    exact minimize f z
  · exact ⟨x, fun z => Nat.le_of_not_gt fun hz => h ⟨z, hz⟩⟩
termination_by f x

/-- At a minimum of the number of monochromatic edges plus vertex costs, changing
one color cannot improve its local cost. Costs may depend on both vertex and color. -/
theorem stable_coloring (toll : Fin n → C → Nat) (initial : C) :
    ∃ s : Fin n → C, ∀ v c, G.neighborsIn s v (s v) + toll v (s v) ≤
      G.neighborsIn s v c + toll v c := by
  let vs := List.finRange n
  obtain ⟨s, hs⟩ := minimize (fun s => G.energy toll s vs) (fun _ => initial)
  refine ⟨s, fun v c => ?_⟩
  let t := fun u => if u = v then c else s u
  have hp := List.perm_cons_erase (List.mem_finRange v)
  have ht : ∀ u ∈ vs.erase v, t u = s u := by
    intro u hu
    simp [t, ((List.nodup_finRange n).mem_erase_iff.mp hu).1]
  have count (a : C) : G.neighborsIn s v a =
      (vs.erase v).countP (fun w => G.adj v w && decide (s w = a)) := by
    simp only [neighborsIn, hp.countP_eq (fun w => G.adj v w && decide (s w = a)),
      List.countP_cons, G.loopless, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, vs]
  have changed : (vs.erase v).countP (fun w => G.adj v w && decide (t w = c)) =
      (vs.erase v).countP (fun w => G.adj v w && decide (s w = c)) :=
    List.countP_congr fun w hw => by rw [ht w hw]
  have h := hs t
  change G.energy toll s (List.finRange n) ≤ G.energy toll t (List.finRange n) at h
  rw [G.energy_perm toll s hp, G.energy_perm toll t hp] at h
  change toll v (s v) + _ + G.energy toll s (vs.erase v) ≤
    toll v (t v) + _ + G.energy toll t (vs.erase v) at h
  have tv : t v = c := by simp [t]
  rw [tv, changed, G.energy_congr toll t s _ ht] at h
  rw [count, count]
  dsimp [vs] at *
  omega

theorem neighborsIn_split (s : Fin n → Bool) (v : Fin n) :
    G.neighborsIn s v false + G.neighborsIn s v true = G.deg v := by
  unfold neighborsIn deg
  rw [← List.countP_eq_length_filter]
  induction List.finRange n with
  | nil => rfl
  | cons w ws ih =>
    cases h : s w <;> cases a : G.adj v w <;> simp [h, a] at * <;> omega

/-- Lovász's two-part decomposition with vertex-dependent degree budgets. -/
theorem lovasz_partition (a b : Fin n → Nat) (h : ∀ v, G.deg v ≤ a v + b v + 1) :
    ∃ s : Fin n → Bool, ∀ v, G.neighborsIn s v (s v) ≤ if s v then b v else a v := by
  obtain ⟨s, hs⟩ := G.stable_coloring (fun v side => if side then a v else b v) false
  refine ⟨s, fun v => ?_⟩
  have sum := G.neighborsIn_split s v
  have localBound := hs v (!(s v))
  have degree := h v
  cases hv : s v <;> simp [hv] at localBound ⊢ <;> omega

end FinGraph
end ReedTriangleFree
