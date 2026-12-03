import InducibilityP4.LowerTransfer

namespace InducibilityP4.FinGraph
namespace Iteration

private def outer {n m : Nat} (hm : 0 < m) (x : Fin (n*m)) : Fin n :=
  ⟨x.val / m, (Nat.div_lt_iff_lt_mul hm).mpr x.isLt⟩

private def inner {n m : Nat} (hm : 0 < m) (x : Fin (n*m)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt _ hm⟩

/-- Replace every vertex of the first graph with a copy of the second graph. -/
def substitute {n m : Nat} (G : FinGraph n) (H : FinGraph m) (hm : 0 < m) : FinGraph (n*m) where
  adj x y := if outer hm x = outer hm y then H.adj (inner hm x) (inner hm y)
    else G.adj (outer hm x) (outer hm y)
  irrefl x := by simp [H.irrefl]
  symm x y := by
    by_cases h : outer hm x = outer hm y
    · simp [h, H.symm]
    · simp [h, Ne.symm h, G.symm]

private def indicator {n : Nat} (G : FinGraph n) (a b c d : Fin n) : Nat :=
  if G.isPath4 a b c d then 1 else 0

private def quadruple {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Nat) : Nat :=
  sumFin fun a => sumFin fun b => sumFin fun c => sumFin fun d => f a b c d

private theorem sum_succ {n : Nat} (f : Fin (n+1) → Nat) :
    sumFin f = f 0 + sumFin (fun i => f i.succ) := by
  simp only [sumFin_eq_sum, List.ofFn_succ, List.sum_cons]

private theorem sum_constant (n c : Nat) : (sumFin (n := n) fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumFin_eq_sum]
  | succ n ih => rw [sum_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_plus {n : Nat} (f g : Fin n → Nat) :
    (sumFin fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin_eq_sum]
  | succ n ih =>
    rw [sum_succ, sum_succ f, sum_succ g, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem sum_monotone {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => simp [sumFin_eq_sum]
  | succ n ih =>
    rw [sum_succ, sum_succ g]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

private theorem sum_singleton {n : Nat} (i : Fin n) (c : Nat) :
    (sumFin fun j => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sum_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · have h (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := by simp [Fin.ext_iff]
      simp [h, sum_constant]
    · have h : i.succ ≠ 0 := by simp [Fin.ext_iff]
      simp [h, ih]

private theorem sum_if {n : Nat} (p : Prop) [Decidable p] (f : Fin n → Nat) :
    (sumFin fun i => if p then f i else 0) = if p then sumFin f else 0 := by
  by_cases h : p <;> simp [h, sum_constant]

private theorem pair_coordinates {n m : Nat} (hm : 0 < m) (i : Fin n) (j : Fin m) :
    outer hm (blockIndex i j) = i ∧ inner hm (blockIndex i j) = j := by
  constructor <;> apply Fin.ext
  · simp [outer, blockIndex, Nat.add_comm (i.val*m), Nat.add_mul_div_right _ _ hm,
      Nat.div_eq_of_lt j.isLt]
  · simp [inner, blockIndex, Nat.mod_eq_of_lt j.isLt]

private theorem sum_over_blocks {n m : Nat} (hm : 0 < m) (f : Fin n → Nat) :
    (sumFin fun x => f (outer hm x)) = m * sumFin f := by
  rw [sumFin_blocks]
  simp only [(pair_coordinates hm _ _).1, sum_constant, sumFin_mul]

private theorem sum_in_block {n m : Nat} (hm : 0 < m) (i : Fin n) (f : Fin m → Nat) :
    (sumFin fun x => if i = outer hm x then f (inner hm x) else 0) = sumFin f := by
  rw [sumFin_blocks]
  simp only [(pair_coordinates hm _ _).1, (pair_coordinates hm _ _).2, sum_if, sum_singleton]

private theorem sum_inside {n m : Nat} (hm : 0 < m) (f : Fin m → Nat) :
    (sumFin (n := n*m) fun x => f (inner hm x)) = n * sumFin f := by
  rw [sumFin_blocks]
  simp only [(pair_coordinates hm _ _).2, sum_constant]

private theorem cross_total {n m : Nat} (hm : 0 < m)
    (f : Fin n → Fin n → Fin n → Fin n → Nat) :
    (quadruple fun a b c d => f (outer hm a) (outer hm b) (outer hm c) (outer hm d)) =
      m^4 * quadruple f := by
  let π := @outer n m hm
  have hd (a b c : Fin n) := sum_over_blocks hm (f a b c)
  have hc (a b : Fin n) :
      (sumFin fun c => sumFin fun d => f a b (π c) (π d)) =
        m * (m * sumFin fun c => sumFin (f a b c)) := by
    simp only [π, hd, sumFin_mul]
    rw [sum_over_blocks hm (fun c => sumFin (f a b c))]
  have hb (a : Fin n) :
      (sumFin fun b => sumFin fun c => sumFin fun d => f a (π b) (π c) (π d)) =
        m * (m * (m * sumFin fun b => sumFin fun c => sumFin (f a b c))) := by
    simp only [hc, sumFin_mul]
    rw [sum_over_blocks hm (fun b => sumFin fun c => sumFin (f a b c))]
  unfold quadruple
  change (sumFin fun a => sumFin fun b => sumFin fun c => sumFin fun d =>
    f (π a) (π b) (π c) (π d)) = _
  simp only [hb, sumFin_mul]
  rw [sum_over_blocks hm (fun a => sumFin fun b => sumFin fun c => sumFin (f a b c))]
  simp [Nat.pow_succ, Nat.mul_assoc]

private theorem internal_total {n m : Nat} (hm : 0 < m)
    (f : Fin m → Fin m → Fin m → Fin m → Nat) :
    (quadruple (n := n*m) fun a b c d =>
      if outer hm a = outer hm b then
        if outer hm a = outer hm c then
          if outer hm a = outer hm d then f (inner hm a) (inner hm b) (inner hm c) (inner hm d)
          else 0
        else 0
      else 0) = n * quadruple f := by
  simp only [quadruple, sum_if, sum_in_block]
  have hc (a b : Fin (n*m)) := sum_in_block hm (outer hm a)
    (fun c => sumFin (f (inner hm a) (inner hm b) c))
  simp only [hc]
  have hb (a : Fin (n*m)) := sum_in_block hm (outer hm a)
    (fun b => sumFin fun c => sumFin (f (inner hm a) b c))
  simp only [hb]
  exact sum_inside hm (fun a => sumFin fun b => sumFin fun c => sumFin (f a b c))

private theorem point_bound {n m : Nat} (hm : 0 < m) (G : FinGraph n) (H : FinGraph m)
    (a b c d : Fin (n*m)) :
    indicator G (outer hm a) (outer hm b) (outer hm c) (outer hm d) +
      (if outer hm a = outer hm b then
        if outer hm a = outer hm c then
          if outer hm a = outer hm d then
            indicator H (inner hm a) (inner hm b) (inner hm c) (inner hm d)
          else 0
        else 0
      else 0) ≤ indicator (substitute G H hm) a b c d := by
  by_cases cross : G.isPath4 (outer hm a) (outer hm b) (outer hm c) (outer hm d) = true
  · have dist := cross
    simp only [isPath4, Bool.and_eq_true, bne_iff_ne] at dist
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := dist
    have lift : (substitute G H hm).isPath4 a b c d = true := by
      apply (path_iff_edges _ _ _ _ _).mpr
      simpa [substitute, Fin.ext_iff, hab,hac,had,hbc,hbd,hcd] using (path_iff_edges _ _ _ _ _).mp cross
    simp [indicator, Fin.ext_iff, hab, lift, cross]
  · simp only [indicator, ite_eq_right cross, Nat.zero_add]
    split <;> rename_i hab
    · split <;> rename_i hac
      · split <;> rename_i had
        · by_cases inside : H.isPath4 (inner hm a) (inner hm b) (inner hm c) (inner hm d) = true
          · have lift : (substitute G H hm).isPath4 a b c d = true := by
              apply (path_iff_edges _ _ _ _ _).mpr
              simpa [substitute, ←hab, ←hac, ←had] using (path_iff_edges _ _ _ _ _).mp inside
            simp [inside, lift]
          · simp [inside]
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- Count the paths using four different outer vertices and those inside one copy. -/
theorem count_substitute {n m : Nat} (G : FinGraph n) (H : FinGraph m) (hm : 0 < m) :
    m^4 * G.p4DirectedCount + n * H.p4DirectedCount ≤ (substitute G H hm).p4DirectedCount := by
  change m^4 * quadruple (indicator G) + n * quadruple (indicator H) ≤ _
  rw [← cross_total hm (indicator G), ←internal_total hm (indicator H)]
  unfold quadruple
  simp only [←sum_plus]
  exact sum_monotone fun a => sum_monotone fun b => sum_monotone fun c =>
    sum_monotone fun d => point_bound hm G H a b c d

private theorem finite_iterates {n : Nat} (G : FinGraph n) (hn : 1 < n) (k : Nat) :
    ∃ H : FinGraph (n ^ k),
      (12 * G.p4DirectedCount) * (n ^ k)^4 ≤
        (n^4-n) * (12 * H.p4DirectedCount) + (12 * G.p4DirectedCount) * n^k := by
  induction k with
  | zero =>
    let H : FinGraph (n^0) := ⟨fun _ _ => false, fun _ => rfl, fun _ _ => rfl⟩
    exact ⟨H, by simp⟩
  | succ k ih =>
    obtain ⟨H, ih⟩ := ih
    let m := n^k
    have hm : 0 < m := Nat.pow_pos (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (n^k)]
    refine ⟨substitute G H hm, ?_⟩
    change 12 * G.p4DirectedCount * (n*m)^4 ≤ _ + 12 * G.p4DirectedCount * (n*m)
    have hd : n^4 - n + n = n^4 := Nat.sub_add_cancel (Nat.le_self_pow (by decide) n)
    have step := Nat.mul_le_mul_left ((n^4-n)*12) (count_substitute G H hm)
    have old := Nat.mul_le_mul_left n ih
    change n * (12 * G.p4DirectedCount * m^4) ≤
      n * ((n^4-n) * (12 * H.p4DirectedCount) + 12 * G.p4DirectedCount * m) at old
    calc
      12 * G.p4DirectedCount * (n*m)^4 =
        ((n^4-n)*12) * (m^4*G.p4DirectedCount) + n * (12*G.p4DirectedCount*m^4) := by
          rw [Nat.mul_pow]
          conv => lhs; rw [←hd]
          simp only [Nat.add_mul, Nat.mul_add]
          ac_rfl
      _ ≤ ((n^4-n)*12) * (m^4*G.p4DirectedCount) +
          n * ((n^4-n) * (12*H.p4DirectedCount) + 12*G.p4DirectedCount*m) :=
        Nat.add_le_add_left old _
      _ = ((n^4-n)*12) * (m^4*G.p4DirectedCount + n*H.p4DirectedCount) +
          12*G.p4DirectedCount*(n*m) := by
        simp only [Nat.mul_add]
        ac_rfl
      _ ≤ _ := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right step (12*G.p4DirectedCount*(n*m))

/-- The limiting density of the balanced iterated substitution is a lower bound. -/
theorem lower_of_iterated {n : Nat} (G : FinGraph n) (hn : 1 < n) :
    Target_InducibilityP4_Lower (12*G.p4DirectedCount) (n^4-n) := by
  have hD : 0 < n^4-n := by
    have h := Nat.pow_lt_pow_right hn (show 1 < 4 by decide)
    simp at h
    omega
  refine ⟨hD, ?_⟩
  intro a b hb hab
  let A := 12*G.p4DirectedCount
  let D := n^4-n
  let k := b*A + 1
  let m := n^k
  obtain ⟨H, hH⟩ := finite_iterates G hn k
  change A * m^4 ≤ D * (12*H.p4DirectedCount) + A * m at hH
  have hm : 0 < m := Nat.pow_pos (by omega)
  have hk : b*A < m := by
    have hh := Nat.lt_pow_self (n := k) hn
    change b*A < n^k
    omega
  have hcube : b*A < m^3 := Nat.lt_of_lt_of_le hk (Nat.le_self_pow (by decide) _)
  have herr : (b*A) * m < m^4 := by
    simpa only [Nat.pow_succ] using Nat.mul_lt_mul_of_pos_right hcube hm
  have hgain := Nat.mul_le_mul_right (m^4) (Nat.succ_le_of_lt hab)
  change (a*D+1)*m^4 ≤ (A*b)*m^4 at hgain
  rw [Nat.add_mul, Nat.one_mul] at hgain
  have htotal := Nat.mul_le_mul_left b hH
  rw [Nat.mul_add] at htotal
  have hbound : D * (a*m^4) < D * (12*H.p4DirectedCount * b) := by
    have hleft : D * (a*m^4) = (a*D)*m^4 := by ac_rfl
    have hright : D * (12*H.p4DirectedCount*b) = b*(D*(12*H.p4DirectedCount)) := by ac_rfl
    rw [hleft, hright]
    rw [show b * (A*m^4) = A*b*m^4 by ac_rfl, ←Nat.mul_assoc b A m] at htotal
    omega
  exact (lower_of_finite H hm).2 a b hb (Nat.lt_of_mul_lt_mul_left hbound)

end Iteration
end InducibilityP4.FinGraph
