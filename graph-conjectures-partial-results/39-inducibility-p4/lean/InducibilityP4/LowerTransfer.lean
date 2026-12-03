import InducibilityP4.Blowup

namespace InducibilityP4.FinGraph

private theorem ofFn_sum_mono {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

private theorem sumFin_prefix {s r : Nat} (f : Fin s → Nat) (g : Fin (s+r) → Nat)
    (h : ∀ i, f i ≤ g (i.castLE (Nat.le_add_right s r))) : sumFin f ≤ sumFin g := by
  rw [sumFin_eq_sum, sumFin_eq_sum, List.ofFn_add (f := g), List.sum_append]
  exact Nat.le_trans (ofFn_sum_mono _ _ h) (Nat.le_add_right _ _)

/-- Extending the vertex set by duplicating a vertex keeps all the original induced paths. -/
private theorem pad_graph {s : Nat} (G : FinGraph s) (hs : 0 < s) (r : Nat) :
    ∃ H : FinGraph (s + r), G.p4DirectedCount ≤ H.p4DirectedCount := by
  let π : Fin (s+r) → Fin s := fun j => if h : j.val < s then ⟨j.val, h⟩ else ⟨0, hs⟩
  have hi (i : Fin s) : π (i.castLE (Nat.le_add_right s r)) = i := by
    simp [π, i.isLt]
  refine ⟨G.pullback π, ?_⟩
  unfold p4DirectedCount
  apply sumFin_prefix
  intro a
  apply sumFin_prefix
  intro b
  apply sumFin_prefix
  intro c
  apply sumFin_prefix
  intro d
  simp [isPath4_pullback, hi]

private theorem fourth_succ_bound (k : Nat) (hk : 1 ≤ k) :
    (k+1)^4 ≤ k^4 + 15*k^3 := by
  have h1 : k ≤ k*k := by simpa using Nat.mul_le_mul_left k hk
  have h2 : k*k ≤ k*k*k := by simpa using Nat.mul_le_mul_left (k*k) hk
  have he : (k+1)^4 = k^4 + 4*(k*k*k) + 6*(k*k) + 4*k + 1 := by
    grind
  rw [he]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  omega

private theorem fourth_ratio {A B k : Nat} (hAB : A < B) (hk : 1 ≤ k)
    (hlarge : 15*A ≤ k) : A * (k+1)^4 ≤ B * k^4 := by
  have herror : A*(15*k^3) ≤ k^4 := by
    calc
      A*(15*k^3) = (15*A)*k^3 := by ac_rfl
      _ ≤ k*k^3 := Nat.mul_le_mul_right _ hlarge
      _ = k^4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  calc
    A*(k+1)^4 ≤ A*(k^4+15*k^3) := Nat.mul_le_mul_left _ (fourth_succ_bound k hk)
    _ = A*k^4 + A*(15*k^3) := Nat.mul_add _ _ _
    _ ≤ A*k^4 + k^4 := Nat.add_le_add_left herror _
    _ = (A+1)*k^4 := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ B*k^4 := Nat.mul_le_mul_right _ hAB

private theorem count_cast {s t : Nat} (h : s = t) (G : FinGraph s) :
    (h ▸ G : FinGraph t).p4DirectedCount = G.p4DirectedCount := by
  cases h
  rfl

/-- A finite graph's path density with replacement is a lower bound on inducibility.
    Balanced blowups supply the copies and at most `n-1` extra vertices fill each order. -/
theorem lower_of_finite {n : Nat} (G : FinGraph n) (hn : 0 < n) :
    Target_InducibilityP4_Lower (12 * G.p4DirectedCount) (n^4) := by
  refine ⟨Nat.pow_pos hn, ?_⟩
  intro a b _ hab
  let A := a * n^4
  refine ⟨(15*A + 1)*n, ?_⟩
  intro m hm
  let k := m / n
  have hk : 15*A+1 ≤ k := (Nat.le_div_iff_mul_le hn).mpr hm
  have hnk : 0 < n*k := Nat.mul_pos hn (by omega)
  have hsize := Nat.mod_add_div m n
  have hrem := Nat.mod_lt m hn
  have heq : n*k + m%n = m := by simpa [k, Nat.add_comm] using hsize
  obtain ⟨H, hH⟩ := pad_graph (G.balancedBlowup hn k) hnk (m%n)
  rw [p4DirectedCount_balancedBlowup] at hH
  suffices result : a*(m*(m-1)*(m-2)*(m-3)) ≤ b*(12*H.p4DirectedCount) by
    exact ⟨heq ▸ H, by rw [count_cast]; exact result⟩
  have hfall : m*(m-1)*(m-2)*(m-3) ≤ m^4 := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.sub_le m 1))
        (Nat.sub_le m 2)) (Nat.sub_le m 3)
  have hupper : m ≤ n*(k+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  calc
    a*(m*(m-1)*(m-2)*(m-3)) ≤ a*m^4 := Nat.mul_le_mul_left _ hfall
    _ ≤ a*(n*(k+1))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hupper 4)
    _ = A*(k+1)^4 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ ((12*G.p4DirectedCount)*b)*k^4 :=
      fourth_ratio hab (by omega) (by dsimp [A] at *; omega)
    _ = b*(12*(k^4*G.p4DirectedCount)) := by ac_rfl
    _ ≤ b*(12*H.p4DirectedCount) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH)

end InducibilityP4.FinGraph
