import InducibilityP4.Targets

namespace InducibilityP4.FinGraph

/-- Vertices with the same image have identical open neighborhoods. -/
def pullback {m n : Nat} (G : FinGraph n) (f : Fin m → Fin n) : FinGraph m where
  adj i j := G.adj (f i) (f j)
  irrefl i := G.irrefl (f i)
  symm i j := G.symm (f i) (f j)

theorem path_iff_edges {n : Nat} (G : FinGraph n) (a b c d : Fin n) :
    G.isPath4 a b c d = true ↔
    G.adj a b = true ∧ G.adj b c = true ∧ G.adj c d = true ∧
    G.adj a c = false ∧ G.adj a d = false ∧ G.adj b d = false := by
  simp only [isPath4, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
  have hab := G.irrefl a
  have hbc := G.irrefl b
  have hcd := G.irrefl c
  have hca := G.symm c a
  have hba := G.symm b a
  have hcb := G.symm c b
  have hdc := G.symm d c
  have hdb := G.symm d b
  grind [Fin.ext_iff]

/-- Even when sample vertices coincide, pulling back the graph preserves the path test. -/
theorem isPath4_pullback {m n : Nat} (G : FinGraph n) (f : Fin m → Fin n)
    (a b c d : Fin m) :
    (G.pullback f).isPath4 a b c d = G.isPath4 (f a) (f b) (f c) (f d) := by
  apply Bool.eq_iff_iff.mpr
  rw [path_iff_edges, path_iff_edges]
  rfl

theorem sumFin_eq_sum {n : Nat} (f : Fin n → Nat) :
    sumFin f = (List.ofFn f).sum := by
  rw [sumFin, List.finRange, ← List.foldl_map, List.map_ofFn, List.sum_eq_foldl_nat]
  rfl

private def projection (n : Nat) (hn : 0 < n) (k : Nat) (i : Fin (n * k)) : Fin n :=
  ⟨i.val % n, Nat.mod_lt _ hn⟩

private theorem sum_projection {n : Nat} (hn : 0 < n) (k : Nat) (f : Fin n → Nat) :
    sumFin (fun i => f (projection n hn k i)) = k * sumFin f := by
  induction k with
  | zero => simp [sumFin_eq_sum]
  | succ k ih =>
    simp only [sumFin_eq_sum] at ih ⊢
    rw [Nat.succ_mul]
    change (List.ofFn (n := n * k + n) _).sum = _
    rw [List.ofFn_add, List.sum_append]
    congr 1
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg f
    apply Fin.ext
    simp [projection, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

theorem sumFin_mul {n : Nat} (k : Nat) (f : Fin n → Nat) :
    sumFin (fun i => k * f i) = k * sumFin f := by
  rw [sumFin_eq_sum, sumFin_eq_sum]
  change (List.ofFn ((fun x => k*x) ∘ f)).sum = _
  rw [← List.map_ofFn]
  generalize List.ofFn f = l
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]

/-- The balanced blowup replaces each vertex by `k` pairwise nonadjacent copies. -/
def balancedBlowup {n : Nat} (G : FinGraph n) (hn : 0 < n) (k : Nat) : FinGraph (n * k) :=
  G.pullback (projection n hn k)

/-- Every directed induced path in the base graph lifts in exactly `k^4` ways. -/
theorem p4DirectedCount_balancedBlowup {n : Nat} (G : FinGraph n) (hn : 0 < n) (k : Nat) :
    (G.balancedBlowup hn k).p4DirectedCount = k ^ 4 * G.p4DirectedCount := by
  let π := projection n hn k
  let F := fun a b c d => if G.isPath4 a b c d then 1 else 0
  have hd (a b c : Fin n) := sum_projection hn k (F a b c)
  have hc (a b : Fin n) :
      (sumFin fun c => sumFin fun d => F a b (π c) (π d)) =
      k * (k * sumFin fun c => sumFin (F a b c)) := by
    simp only [π, hd, sumFin_mul]
    rw [sum_projection hn k (fun c => sumFin (F a b c))]
  have hb (a : Fin n) :
      (sumFin fun b => sumFin fun c => sumFin fun d => F a (π b) (π c) (π d)) =
      k * (k * (k * sumFin fun b => sumFin fun c => sumFin (F a b c))) := by
    simp only [hc, sumFin_mul]
    rw [sum_projection hn k (fun b => sumFin fun c => sumFin (F a b c))]
  simp only [p4DirectedCount, balancedBlowup, isPath4_pullback]
  change (sumFin fun a => sumFin fun b => sumFin fun c => sumFin fun d =>
    F (π a) (π b) (π c) (π d)) = k^4 * _
  simp only [hb, sumFin_mul]
  rw [sum_projection hn k (fun a => sumFin fun b => sumFin fun c => sumFin (F a b c))]
  simp [F, Nat.pow_succ, Nat.mul_assoc]

end InducibilityP4.FinGraph

namespace InducibilityP4

private theorem falling_lt_pow4 (m : Nat) (hm : 0 < m) :
    m * (m-1) * (m-2) * (m-3) < m^4 := by
  have h : m * (m-1) < m*m :=
    Nat.mul_lt_mul_of_pos_left (by omega) hm
  calc
    _ ≤ m * (m-1) * m * m :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
    _ < m*m*m*m := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hm) hm
    _ = m^4 := by simp [Nat.pow_succ]

/-- Every asymptotic upper bound already holds at every order with denominator `n^4`. -/
theorem asymptotic_implies_allOrders {p q : Nat}
    (h : Target_InducibilityP4_Asymptotic p q) : Target_InducibilityP4_AllOrders p q := by
  obtain ⟨hq, h⟩ := h
  refine ⟨hq, ?_⟩
  intro n G
  cases n with
  | zero => simp [FinGraph.p4DirectedCount, FinGraph.sumFin_eq_sum]
  | succ t =>
    let n := t+1
    have hn : 0 < n := Nat.succ_pos _
    let C := 12 * G.p4DirectedCount
    change q * C ≤ p * n^4
    apply Nat.le_of_not_gt
    intro hfail
    rw [Nat.mul_comm q C] at hfail
    have hC : 0 < C := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hfail)
    obtain ⟨N, hN⟩ := h C (n^4) (Nat.pow_pos hn) hfail
    let k := N+1
    have hk : 0 < k := Nat.succ_pos _
    have hNk : N ≤ n*k :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left k hn)
    have hB := hN (n*k) hNk (G.balancedBlowup hn k)
    rw [FinGraph.p4DirectedCount_balancedBlowup] at hB
    have heq : n^4 * (12 * (k^4 * G.p4DirectedCount)) = C * (n*k)^4 := by
      dsimp [C]
      rw [Nat.mul_pow]
      ac_rfl
    rw [heq] at hB
    have hlt := Nat.mul_lt_mul_of_pos_left (falling_lt_pow4 (n*k) (Nat.mul_pos hn hk)) hC
    exact (Nat.not_le_of_gt hlt) hB

end InducibilityP4

namespace InducibilityP4.FinGraph

/-- Encode a pair of indices using consecutive blocks of size `k`. -/
def blockIndex {n k : Nat} (i : Fin n) (j : Fin k) : Fin (n*k) :=
  ⟨i.val*k+j.val, calc
    _ < i.val*k+k := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*k := (Nat.succ_mul _ _).symm
    _ ≤ n*k := Nat.mul_le_mul_right k i.isLt⟩

private theorem sum_blocks_nat (n k : Nat) (f : Nat → Nat) :
    (sumFin fun x : Fin (n*k) => f x.val) =
    (sumFin fun i : Fin n => sumFin fun j : Fin k => f (i.val*k+j.val)) := by
  induction n with
  | zero => rw [Nat.zero_mul]; simp [sumFin_eq_sum]
  | succ n ih =>
    simp only [sumFin_eq_sum] at ih ⊢
    rw [Nat.succ_mul, List.ofFn_add (n := n*k) (m := k), List.sum_append,
      List.ofFn_succ_last (n := n), List.sum_append]
    simp [ih]

theorem sumFin_blocks {n k : Nat} (f : Fin (n*k) → Nat) :
    sumFin f = sumFin (fun i => sumFin (fun j => f (blockIndex i j))) := by
  let g := fun v => if hv : v < n*k then f ⟨v,hv⟩ else 0
  have lt (i : Fin n) (j : Fin k) : i.val * k + j.val < n*k := (blockIndex i j).isLt
  simpa [g, blockIndex, lt] using sum_blocks_nat n k g

end InducibilityP4.FinGraph

namespace InducibilityP4

/-- Cancel a cubic error when comparing two integer fourth-order terms. -/
theorem le_of_scaled_cubic_error {A B D k : Nat} (hk : D < k)
    (h : k^4*A ≤ k^4*B + k^3*D) : A ≤ B := by
  have hscale : k^3 * (k*A) ≤ k^3 * (k*B + D) := by
    simpa only [Nat.mul_add, Nat.pow_succ k 3, Nat.mul_assoc] using h
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
  have hle := Nat.le_of_mul_le_mul_left hscale (Nat.pow_pos hkpos)
  apply Nat.le_of_not_gt
  intro hgt
  have hstep := Nat.mul_le_mul_left k hgt
  rw [Nat.mul_succ] at hstep
  omega

/-- An eventual cubic counting error disappears on balanced blowups. -/
theorem allOrders_of_cubic_error {p q C N : Nat} (hq : 0 < q)
    (h : ∀ m, N ≤ m → ∀ H : FinGraph m,
      q * (12 * H.p4DirectedCount) ≤ p * m^4 + C * m^3) :
    Target_InducibilityP4_AllOrders p q := by
  refine ⟨hq, ?_⟩
  intro n G
  cases n with
  | zero => simp [FinGraph.p4DirectedCount, FinGraph.sumFin_eq_sum]
  | succ t =>
    let n := t+1
    let k := N + C*n^3 + 1
    have hn : 0 < n := Nat.succ_pos _
    have hk : C*n^3 < k := by dsimp [k]; omega
    have hNk : N ≤ n*k :=
      Nat.le_trans (by dsimp [k]; omega) (Nat.le_mul_of_pos_left k hn)
    have hB := h (n*k) hNk (G.balancedBlowup hn k)
    rw [FinGraph.p4DirectedCount_balancedBlowup, Nat.mul_pow, Nat.mul_pow] at hB
    let A := q * (12 * G.p4DirectedCount)
    let B := p * n^4
    apply le_of_scaled_cubic_error (A := A) (B := B) hk
    simpa only [A, B, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hB

end InducibilityP4
