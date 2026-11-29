import AntimagicTrees.FourSwapTable

namespace AntimagicTrees

/-- A unit preserves and reflects every signed zero-sum equation. -/
theorem unit_scale_zero_iff (q u : Nat) (unit : u.gcd q = 1) (s : Int) :
    ((u : Int)*s) % q = 0 ↔ s % q = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h
    apply Int.natAbs_dvd_natAbs.mp
    have h' := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_mul] at h'
    exact (Nat.Coprime.symm unit).dvd_of_dvd_mul_left h'
  · exact Int.dvd_mul_of_dvd_right

/-- Scaling also preserves and reflects equality between signed residues. -/
theorem unit_scale_residue_iff (q u : Nat) (unit : u.gcd q = 1) (x y : Int) :
    ((u : Int)*x) % q = ((u : Int)*y) % q ↔ x % q = y % q := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.mul_sub,
    unit_scale_zero_iff q u unit, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]

/-- Nonzero sign-pair representatives left after scaling the initial core. -/
def remainingAfterUnit (q e u : Nat) : List Nat :=
  let scaled := (List.range e).map fun i =>
    let a := (u * (i + 1)) % q
    min a (q - a)
  ((List.range (q / 2)).map (· + 1)).filter fun i => !scaled.contains i

def NoAdmissibleTriple (q : Nat) (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, admissible q (a,b,c) = false

instance (q xs) : Decidable (NoAdmissibleTriple q xs) := by
  unfold NoAdmissibleTriple
  infer_instance

theorem no_unit_packing_at_twenty_seven :
    ∀ u : Fin 27, u.val.gcd 27 = 1 →
      NoAdmissibleTriple 27 (remainingAfterUnit 27 9 u.val) := by decide

theorem no_unit_packing_at_fifteen :
    ∀ u : Fin 15, u.val.gcd 15 = 1 →
      NoAdmissibleTriple 15 (remainingAfterUnit 15 4 u.val) := by decide

/-- Child numbering for the path of seven degree-four vertices, with four
pendant edges subdivided at alternate vertices of the path. -/
def order27Children (v : Fin 27) : List (Fin 27) :=
  [[1,7,9,10],[2,11,12],[3,13,15],[4,16,17],[5,18,20],[6,21,22],[23,25,26],
   [8],[],[],[],[],[],[14],[],[],[],[],[19],[],[],[],[],[24],[],[],[]][v.val]!

private def order27Incoming (v : Fin 27) : Fin 27 :=
  [0,19,26,10,1,7,16,8,14,4,23,25,3,5,6,12,2,24,11,21,9,18,20,22,13,15,17][v.val]!

private def order27Sum (v : Fin 27) :=
  (order27Incoming v).val + ((order27Children v).map fun i => (order27Incoming i).val).sum

/-- The alternative core gives a full edge-graceful labeling of this rooted
shape, for every vertex numbering and every ordering of the children. -/
theorem gracefulAt_order27_example (T : FinTree 27) (r : Fin 27)
    (index : Fin 27 → Fin 27) (injective : ∀ i j, index i = index j → i = j)
    (onto : ∀ j, ∃ i, index i = j) (root : index r = 0)
    (kids : ∀ v, ((children T r v).map index).Perm (order27Children (index v))) :
    GracefulAt T r := by
  let g := order27Incoming ∘ index
  have bij : RootBijection 0 order27Incoming := by unfold RootBijection; decide
  have hg : RootBijection r g := by
    refine ⟨by simpa [g,root] using bij.1,fun i j h => injective i j (bij.2.1 _ _ h),?_⟩
    intro y
    obtain ⟨j,hj⟩ := bij.2.2 y
    obtain ⟨i,hi⟩ := onto j
    exact ⟨i,by simp [g,hi,hj]⟩
  have eval v : rootedSum T r g v = order27Sum (index v) := by
    have h := ((kids v).map (fun i => (order27Incoming i).val)).sum_nat
    exact congrArg ((g v).val + ·) (by simpa [List.map_map,g,Function.comp_def] using h)
  have unique : ∀ i j : Fin 27, order27Sum i % 27 = order27Sum j % 27 → i = j := by decide
  apply gracefulAt_of_rooted T r g hg
  · intro u v eq
    rw [eval,eval] at eq
    exact injective u v (unique _ _ eq)
  · rw [eval,root]
    decide

end AntimagicTrees
