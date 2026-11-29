import RamseyMult.FiniteModel

/- Four-vertex specialization of the finite averaging argument in FiniteModel. -/
namespace RamseyMult.Four
open ErdosC89b

def isAllColorK4 (b : Bool) (c : Fin N → Fin N → Bool) (a u v w : Fin N) :=
  (c a u == b) && (c a v == b) && (c a w == b) && (c u v == b) && (c u w == b) && (c v w == b)

def isMonoK4 (c : Fin N → Fin N → Bool) (a b d e : Fin N) :=
  isAllColorK4 true c a b d e || isAllColorK4 false c a b d e

theorem isMonoK4_add (c : Fin N → Fin N → Bool) (a b d e : Fin N) :
    (if isMonoK4 c a b d e then 1 else 0) =
    (if isAllColorK4 true c a b d e then 1 else 0) +
    (if isAllColorK4 false c a b d e then 1 else 0) := by
  unfold isMonoK4 isAllColorK4
  cases c a b <;> simp

def count4Tuples (N : Nat) (P : Fin N → Fin N → Fin N → Fin N → Bool) :=
  finSum N fun a => finSum N fun b => finSum N fun c => finSum N fun d =>
    if h : a < b ∧ b < c ∧ c < d ∧ d < N then
      if P ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ then 1 else 0
    else 0

def monoK4Count (N : Nat) (c : Fin N → Fin N → Bool) := count4Tuples N (isMonoK4 c)
def choose4 (N : Nat) := count4Tuples N (fun _ _ _ _ => true)
def prod6 (W : Nat → Nat → Nat) (a b c d : Nat) :=
  W a b * W a c * W a d * W b c * W b d * W c d
def homK4 (M : Nat) (W : Nat → Nat → Nat) :=
  finSum M fun a => finSum M fun b => finSum M fun c => finSum M fun d => prod6 W a b c d

def edges (a b c d : Fin N) := [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]
def sel4 (a b c d : Fin N) (e : Fin N × Fin N) := decide (e ∈ edges a b c d)

private theorem valid_nodup {es : List (Fin N × Fin N)} (h : ValidEdges es) : es.Nodup := by
  induction es with
  | nil => exact List.nodup_nil
  | cons e es ih => cases e; exact List.nodup_cons.mpr ⟨h.2.1, ih h.2.2⟩

private theorem selected (a b c d : Fin N) (h1 : a.val < b.val) (h2 : b.val < c.val)
    (h3 : c.val < d.val) :
    ((allPairs N).filter (sel4 a b c d)).Perm (edges a b c d) := by
  apply (List.perm_ext_iff_of_nodup ((valid_nodup (validEdges_allPairs N)).filter _)
    (show (edges a b c d).Nodup by simp [edges, List.nodup_cons, Fin.ext_iff]; omega)).mpr
  intro e
  simp only [List.mem_filter, sel4, decide_eq_true_eq, and_iff_right_iff_imp]
  rcases e with ⟨u,v⟩
  simp [edges, mem_allPairs_iff]
  grind

private theorem all_sel4_eq_isAllColorK4 (b : Bool) (c : Fin N → Fin N → Bool)
    (i j k l : Fin N) (h1 : i.val < j.val) (h2 : j.val < k.val) (h3 : k.val < l.val) :
    (allPairs N).all (fun e => !sel4 i j k l e || (c e.1 e.2 == b)) =
    isAllColorK4 b c i j k l := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', sel4, decide_eq_false_iff_not]
  simp [isAllColorK4, edges]
  constructor
  · intro h
    have hh (u v : Fin N) (huv : u.val < v.val) := h u v ((mem_allPairs_iff N u v).mpr huv)
    grind
  · grind
theorem exists_coloring_le_graphon (M D : Nat) (hM : 0 < M) (hD : 0 < D)
    (R : Nat → Nat → Nat) (hLe : ∀ x < M, ∀ y < M, R x y ≤ D) (N : Nat) :
    ∃ c : Fin N → Fin N → Bool,
      (∀ i j, c i j = c j i) ∧
      D ^ 6 * M ^ 4 * monoK4Count N c ≤
      choose4 N * (homK4 M R + homK4 M (fun x y => D - R x y)) := by
  let es := allPairs N
  let c0 : Fin N → Fin N → Bool := fun _ _ => false
  have hc0 : ∀ x y, c0 x y = c0 y x := fun _ _ => rfl
  -- Step 1: Compute exact edgeWeightSum for ANY valid φ (∀ i, φ i < M):
  have hedge : ∀ (φ : Fin N → Nat), (∀ i, φ i < M) →
      D ^ 6 * edgeWeightSum R D φ (monoK4Count N) es c0 =
      D ^ es.length *
        finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 =>
          if h : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < N then
            prod6 R (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩) +
            prod6 (fun x y => D - R x y) (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩)
          else 0)))) := by
    intro φ hφ
    have hLeφ : ∀ x y : Fin N, R (φ x) (φ y) ≤ D := fun x y => hLe _ (hφ x) _ (hφ y)
    unfold monoK4Count count4Tuples
    simp only [edgeWeightSum_finSum, ← finSum_mul_left]
    apply finSum_congr; intro i0 _; apply finSum_congr; intro i1 _
    apply finSum_congr; intro i2 _; apply finSum_congr; intro i3 _
    split
    · rename_i h
      let j0 : Fin N := ⟨i0, by omega⟩
      let j1 : Fin N := ⟨i1, by omega⟩
      let j2 : Fin N := ⟨i2, by omega⟩
      let j3 : Fin N := ⟨i3, by omega⟩
      rw [edgeWeightSum_congr R D φ _ _ (fun c => isMonoK4_add c j0 j1 j2 j3) es c0,
          edgeWeightSum_add, Nat.mul_add]
      have hT : ∀ (b : Bool),
          D ^ 6 * edgeWeightSum R D φ (fun c => if isAllColorK4 b c j0 j1 j2 j3 then 1 else 0) es c0 =
          D ^ es.length * prod6 (if b then R else fun x y => D - R x y) (φ j0) (φ j1) (φ j2) (φ j3) := by
        intro b
        rw [edgeWeightSum_congr R D φ _ _ (fun c => by
          rw [← all_sel4_eq_isAllColorK4 b c j0 j1 j2 j3 h.1 h.2.1 h.2.2.1]) es c0]
        rw [edgeWeightSum_ignore_set R D φ b (sel4 j0 j1 j2 j3) es c0 (validEdges_allPairs N) hLeφ]
        have hflt := selected j0 j1 j2 j3 h.1 h.2.1 h.2.2.1
        have hlen : (es.filter (sel4 j0 j1 j2 j3)).length = 6 := by
          exact hflt.length_eq
        rw [← hlen]
        have hfm := foldr_sel_mul_pow D (sel4 j0 j1 j2 j3)
          (fun e => if b then R (φ e.1) (φ e.2) else D - R (φ e.1) (φ e.2)) es
        rw [hfm]
        congr 1
        dsimp only [es]
        rw [hflt.foldr_eq' (f := fun e acc => (if b then R (φ e.1) (φ e.2) else D - R (φ e.1) (φ e.2)) * acc) (fun _ _ _ _ _ => Nat.mul_left_comm ..) 1]
        cases b <;> simp [edges, prod6, Nat.mul_assoc]
      rw [hT true, hT false, ← Nat.mul_add]
      rfl
    · have hz : ∀ (l : List (Fin N × Fin N)) (c' : Fin N → Fin N → Bool),
          edgeWeightSum R D φ (fun _ => 0) l c' = 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons e l ih => rcases e with ⟨u, v⟩; intro c'; simp [edgeWeightSum, ih]
      simp [hz es c0]
  -- Step 2: Apply pigeonhole over φ : Fin N → Nat (vertSum M N)!
  have hver_congr : ∀ (k : Nat) (F G : (Fin k → Nat) → Nat),
      (∀ φ, (∀ i, φ i < M) → F φ = G φ) → vertSum M k F = vertSum M k G := by
    intro k
    induction k with
    | zero => intro F G h; exact h _ (fun i => Fin.elim0 i)
    | succ k ih =>
      intro F G h
      simp only [vertSum]
      apply finSum_congr; intro v hv
      apply ih; intro φ hφ
      apply h; intro i; split; exact hφ _; exact hv
  let F_main : (Fin N → Nat) → Nat := fun φ => edgeWeightSum R D φ (monoK4Count N) es c0
  have htot : M ^ 4 * (D ^ 6 * vertSum M N F_main) =
      M ^ N * (D ^ es.length * (choose4 N * (homK4 M R + homK4 M (fun x y => D - R x y)))) := by
    rw [← vertSum_mul_left]
    rw [hver_congr N (fun φ => D ^ 6 * F_main φ) _ hedge]
    rw [vertSum_mul_left, Nat.mul_left_comm (M ^ 4) (D ^ es.length)]
    have hinner : M ^ 4 * vertSum M N (fun φ =>
        finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 =>
          if h : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < N then
            prod6 R (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩) +
            prod6 (fun x y => D - R x y) (φ ⟨i0, by omega⟩) (φ ⟨i1, by omega⟩) (φ ⟨i2, by omega⟩) (φ ⟨i3, by omega⟩)
          else 0))))) =
      M ^ N * (choose4 N * (homK4 M R + homK4 M (fun x y => D - R x y))) := by
      simp only [vertSum_finSum, ← finSum_mul_left]
      unfold choose4 count4Tuples
      simp only [← finSum_mul_right, ← finSum_mul_left]
      apply finSum_congr; intro i0 _; apply finSum_congr; intro i1 _
      apply finSum_congr; intro i2 _; apply finSum_congr; intro i3 _
      split
      · rename_i h
        rw [vertSum_add, Nat.mul_add]
        have hr := vertSum_eval4 M (prod6 R) N ⟨i0, by omega⟩ ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i3, by omega⟩ h.1 h.2.1 h.2.2.1
        have hb := vertSum_eval4 M (prod6 (fun x y => D - R x y)) N ⟨i0, by omega⟩ ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i3, by omega⟩ h.1 h.2.1 h.2.2.1
        rw [hr, hb]; unfold homK4; simp [Nat.mul_add]
      · simp [vertSum_zero]
    rw [hinner, Nat.mul_left_comm]
  -- Step 3: Pigeonhole on φ, then pigeonhole on c!
  have ⟨φ, hφ_lt, hφ_le⟩ := vertSum_exists M N hM F_main
  have hLeφ : ∀ x y : Fin N, R (φ x) (φ y) ≤ D := fun x y => hLe _ (hφ_lt x) _ (hφ_lt y)
  have ⟨c, hcsym, hcle⟩ := edgeWeightSum_exists R D φ hLeφ (monoK4Count N) es c0 hc0
  refine ⟨c, hcsym, ?_⟩
  have h1 : M ^ N * (D ^ es.length * (D ^ 6 * M ^ 4 * monoK4Count N c)) ≤
      M ^ N * (D ^ es.length * (choose4 N * (homK4 M R + homK4 M (fun x y => D - R x y)))) := by
    have hstep1 : D ^ 6 * M ^ 4 * (D ^ es.length * monoK4Count N c) ≤
        D ^ 6 * M ^ 4 * F_main φ := Nat.mul_le_mul_left _ hcle
    have hstep2 : M ^ N * (D ^ 6 * M ^ 4 * (D ^ es.length * monoK4Count N c)) ≤
        M ^ N * (D ^ 6 * M ^ 4 * F_main φ) := Nat.mul_le_mul_left _ hstep1
    have hstep3 : M ^ N * (D ^ 6 * M ^ 4 * F_main φ) =
        M ^ 4 * (D ^ 6 * (M ^ N * F_main φ)) := by ac_rfl
    have hstep4 : M ^ 4 * (D ^ 6 * (M ^ N * F_main φ)) ≤
        M ^ 4 * (D ^ 6 * vertSum M N F_main) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hφ_le)
    have hL : M ^ N * (D ^ es.length * (D ^ 6 * M ^ 4 * monoK4Count N c)) =
        M ^ N * (D ^ 6 * M ^ 4 * (D ^ es.length * monoK4Count N c)) := by ac_rfl
    rw [hL]
    exact Nat.le_trans hstep2 (by rw [hstep3]; exact Nat.le_trans hstep4 (Nat.le_of_eq htot))
  have hpow_pos : ∀ {a : Nat}, 0 < a → ∀ n, 0 < a ^ n := by
    intro a ha n
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h1 (hpow_pos hM N)) (hpow_pos hD es.length)

theorem choose4_formula (N : Nat) :
    24 * choose4 N = N * (N - 1) * (N - 2) * (N - 3) := by
  have h5 : choose4 N = chooseK 4 N := by
    unfold choose4 count4Tuples
    -- Peel inner layers one at a time by swapping the largest variable outward:
    have hsw : ∀ (g : Nat → Nat → Nat → Nat → Nat),
        finSum N (fun i0 => finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => g i0 i1 i2 i3)))) =
        finSum N (fun i3 => finSum N (fun i2 => finSum N (fun i1 => finSum N (fun i0 => g i0 i1 i2 i3)))) := by
      intro g
      -- Step 2: move i3 out past i2, i1, i0
      have q1 : ∀ a b, finSum N (fun i2 => finSum N (fun i3 => g a b i2 i3)) =
          finSum N (fun i3 => finSum N (fun i2 => g a b i2 i3)) := fun _ _ => finSum_swap N N _
      have q2 : ∀ a, finSum N (fun i1 => finSum N (fun i2 => finSum N (fun i3 => g a i1 i2 i3))) =
          finSum N (fun i3 => finSum N (fun i1 => finSum N (fun i2 => g a i1 i2 i3))) := fun a => by
        rw [finSum_congr (fun i1 _ => q1 a i1), finSum_swap N N]
      rw [finSum_congr (fun i0 _ => q2 i0), finSum_swap N N]; apply finSum_congr; intro i3 _
      -- Step 3: move i2 out past i1, i0
      have r1 : ∀ a, finSum N (fun i1 => finSum N (fun i2 => g a i1 i2 i3)) =
          finSum N (fun i2 => finSum N (fun i1 => g a i1 i2 i3)) := fun _ => finSum_swap N N _
      rw [finSum_congr (fun i0 _ => r1 i0), finSum_swap N N]; apply finSum_congr; intro i2 _
      -- Step 4: swap i0 and i1
      exact finSum_swap N N _
    rw [hsw]
    simp only [chooseK]
    apply finSum_congr; intro i3 hi3
    rw [← finSum_trunc N i3 _ (by omega)]; apply finSum_congr; intro i2 hi2
    by_cases h23 : i2 < i3
    · simp only [h23, ↓reduceIte]
      rw [← finSum_trunc N i2 _ (by omega)]; apply finSum_congr; intro i1 hi1
      by_cases h12 : i1 < i2
      · simp only [h12, ↓reduceIte]
        rw [← finSum_trunc N i1 _ (by omega)]; apply finSum_congr; intro i0 hi0
        by_cases h01 : i0 < i1
        · have hcond : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < N := ⟨h01, h12, h23, hi3⟩
          simp [h01, hcond]
        · simp [h01]
      · simp only [h12, ↓reduceIte]
        exact Eq.trans (finSum_congr (fun i0 _ => by simp)) (finSum_zero N)
    · simp only [h23, ↓reduceIte]
      exact Eq.trans (finSum_congr (fun i1 _ => Eq.trans (finSum_congr (fun i0 _ => by simp)) (finSum_zero N))) (finSum_zero N)
  rw [h5]
  have hf := fact_mul_chooseK 4 N
  simp only [fact, fallFact, Nat.one_mul, Nat.sub_zero] at hf
  exact hf
end RamseyMult.Four
