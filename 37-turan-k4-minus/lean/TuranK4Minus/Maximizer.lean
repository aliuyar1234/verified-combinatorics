import TuranK4Minus.Variations

namespace TuranK4Minus.Variations
open FlagBound (s s_mul s_mul_right s_add s_neg s_const)

def Feasible (M : Int) (w : Weights n) : Prop :=
  (∀ i, 0 ≤ w i) ∧ s (List.finRange n) w = M

private theorem mono (l : List α) (f g : α → Int) (h : ∀ i, f i ≤ g i) :
    s l f ≤ s l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i _ ih => exact Int.add_le_add (h i) ih

theorem cubic_le_mass (H : Hypergraph3 n) (hw : Feasible M w) : cubic H w ≤ M*M*M := by
  let l := List.finRange n
  have le : cubic H w ≤ s l (fun a => s l (fun b => s l (fun c => w a*w b*w c))) := by
    unfold cubic tri
    iterate 3 (apply mono; intro)
    split
    · simp
    · simp only [Int.mul_zero]; exact Int.mul_nonneg (Int.mul_nonneg (hw.1 _) (hw.1 _)) (hw.1 _)
  simp only [s_mul, s_mul_right, l, hw.2] at le
  exact le

/-- At fixed mass, choose a maximizer by minimizing the integer deficit below M³. -/
theorem exists_maximizer (H : Hypergraph3 n) (init : Weights n) (hi : Feasible M init) :
    ∃ w, Feasible M w ∧ ∀ v, Feasible M v → cubic H v ≤ cubic H w := by
  classical
  let loss (w : Weights n) := (M*M*M - cubic H w).toNat
  suffices ∀ k (u : Weights n), loss u = k → Feasible M u →
      ∃ w, Feasible M w ∧ ∀ v, Feasible M v → cubic H v ≤ cubic H w from
    this _ init rfl hi
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hu hfu
    by_cases best : ∀ v, Feasible M v → cubic H v ≤ cubic H u
    · exact ⟨u,hfu,best⟩
    · obtain ⟨v,hv⟩ := Classical.not_forall.mp best
      have hf : Feasible M v := Classical.byContradiction (fun h => hv (fun h' => False.elim (h h')))
      have lt : cubic H u < cubic H v := Int.lt_of_not_ge (fun hh => hv (fun _ => hh))
      have top := cubic_le_mass H hf
      apply ih (loss v) _ v rfl hf
      dsimp [loss] at hu ⊢
      omega

private theorem point_mass (u : Fin n) : s (List.finRange n) (point u) = 1 := by
  unfold point
  simpa only [List.mem_finRange,ite_true] using
    select (List.finRange n) u (fun _ => (1 : Int)) (List.nodup_finRange n)

theorem feasible_transfer {w : Weights n} (hf : Feasible M w) (u v : Fin n) (pos : 0 < w u) :
    Feasible M (fun i => w i + (point v i - point u i)) := by
  constructor
  · intro i
    have := hf.1 i
    by_cases h : i=u <;> by_cases h' : i=v <;> simp_all [point] <;> omega
  · simp only [Int.sub_eq_add_neg,s_add,s_neg,point_mass,hf.2]; omega

theorem link_gap (H : Hypergraph3 n) (hf : Feasible M w)
    (best : ∀ v, Feasible M v → cubic H v ≤ cubic H w)
    (u v : Fin n) (hu : 0 < w u) :
    tri H (point v) w w - tri H (point u) w w ≤ 2*M := by
  have first := stationarity_at_maximum H w u v (best _ (feasible_transfer hf u v hu))
  have pair : tri H (point u) (point v) w ≤ M := by
    rw [pair_value,← hf.2]
    apply mono; intro i
    split <;> simp [hf.1]
  omega

theorem degree_floor (H : Hypergraph3 n) (hf : Feasible M w)
    (best : ∀ v, Feasible M v → cubic H v ≤ cubic H w)
    (u : Fin n) (hu : 0 < w u) :
    cubic H w ≤ M * (tri H (point u) w w + 2*M) := by
  let l := List.finRange n
  have expand : cubic H w = s l (fun v => w v * tri H (point v) w w) := by
    conv => rhs; arg 2; intro v; rw [tri_point]
    simp only [← s_mul, cubic, tri, l, Int.mul_assoc]
  rw [expand,← hf.2]
  rw [← s_mul_right]
  apply mono
  intro v
  apply Int.mul_le_mul_of_nonneg_left _ (hf.1 v)
  have h := link_gap H hf best u v hu
  rw [hf.2]
  omega

end TuranK4Minus.Variations
