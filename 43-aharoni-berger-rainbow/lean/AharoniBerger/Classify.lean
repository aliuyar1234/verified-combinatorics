import AharoniBerger.Small
import AharoniBerger.TreeSAT
import AharoniBerger.FiveAlign
import AharoniBerger.Reindex

namespace AharoniBerger.Solution

/-- The two matchings cover the same vertices on each side. -/
def SameSupports {n m L R} (F : MatchingFamily n m L R) (c d : Fin n) : Prop :=
  (∀ i, ∃ j, (F.edge c i).1 = (F.edge d j).1) ∧
  (∀ i, ∃ j, (F.edge c i).2 = (F.edge d j).2) ∧
  (∀ j, ∃ i, (F.edge c i).1 = (F.edge d j).1) ∧
  (∀ j, ∃ i, (F.edge c i).2 = (F.edge d j).2)

/-- The colors give the same matching when their edges are viewed as endpoint pairs. -/
def SameEdges {n m L R} (F : MatchingFamily n m L R) (c d : Fin n) : Prop :=
  (∀ i, ∃ j, F.edge c i = F.edge d j) ∧ (∀ j, ∃ i, F.edge c i = F.edge d j)

/-- The colors share no endpoint pair. -/
def DisjointEdges {n m L R} (F : MatchingFamily n m L R) (c d : Fin n) : Prop :=
  ∀ i j, F.edge c i ≠ F.edge d j

/-- An alternating six-cycle with one of its two perfect matchings doubled. -/
def DoubledSixCycle {L R} (F : MatchingFamily 3 3 L R) : Prop :=
  SameSupports F 0 1 ∧ SameSupports F 0 2 ∧
  ((SameEdges F 0 1 ∧ DisjointEdges F 0 2) ∨
   (SameEdges F 0 2 ∧ DisjointEdges F 0 1) ∨
   (SameEdges F 1 2 ∧ DisjointEdges F 0 1))

open Incidence

private theorem coincides_iff [DecidableEq α] {m n} (x : Fin m → α) (y : Fin n → α)
    (i : Fin m) (j : Fin n) : coincides x y i j = true ↔ x i = y j := decide_eq_true_iff

private def BothSupports {m} (a d : Rel m m) : Prop :=
  (∀ i, ∃ j, a i j = true) ∧ (∀ i, ∃ j, d i j = true) ∧
  (∀ j, ∃ i, a i j = true) ∧ (∀ j, ∃ i, d i j = true)

private def BothEqual {m} (a d : Rel m m) : Prop :=
  (∀ i, ∃ j, a i j = true ∧ d i j = true) ∧
  (∀ j, ∃ i, a i j = true ∧ d i j = true)

private def BothDisjoint {m} (a d : Rel m m) : Prop :=
  ∀ i j, ¬ (a i j = true ∧ d i j = true)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem twoMatrices (a d : Rel 2 2) (ha : Independent a) (hd : Independent d) :
    (∀ i j, a i j || d i j) ↔ BothSupports a d ∧ BothDisjoint a d := by
  simp +decide only [Independent, BothSupports, BothDisjoint, Fin.forall_fin_succ,
    Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, and_true,
    false_implies, true_implies] at *
  grind (splits := 18)

-- Both overlaps with the first color can be aligned independently on the left.
private def diag (x : Fin 3 → Bool) (i j : Fin 3) : Bool := if i = j then x i else false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem threeMatrices (x y : Fin 3 → Bool) (c d e f : Rel 3 3)
    (hc : Independent c)
    (hd : Independent d) (he : Independent e) (hf : Independent f)
    (hl : Consistent (diag x) (diag y) c) (hr : Consistent d e f) :
    Covered (diag x) (diag y) c d e f ↔ BothSupports (diag x) d ∧ BothSupports (diag y) e ∧
      ((BothEqual (diag x) d ∧ BothDisjoint (diag y) e) ∨
       (BothEqual (diag y) e ∧ BothDisjoint (diag x) d) ∨
       (BothEqual c f ∧ BothDisjoint (diag x) d)) := by
  simp +decide only [diag, ite_true, ite_false, Bool.false_or, Bool.or_false, Bool.false_eq_true,
    false_and, not_false_eq_true, true_and, Independent, Consistent, Covered, BothSupports,
    BothEqual, BothDisjoint,
    Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero,
    or_false, and_true, false_implies, true_implies] at *
  kernel_bv_decide


private theorem twoColors {m L R} (F : MatchingFamily 2 m L R) :
    ¬ F.HasRainbowMatching ↔ ∀ i j, leftRel F 0 1 i j || rightRel F 0 1 i j := by
  constructor
  · intro h i j
    apply Classical.byContradiction
    intro hn
    simp only [leftRel, rightRel, coincides_iff, left, right, Bool.or_eq_true,
      not_or] at hn
    apply h
    refine ⟨fun c => if c = 0 then i else j, ?_⟩
    intro c d hne
    revert hne
    match c, d with
    | 0, 0 | 1, 1 => simp
    | 0, 1 => simpa using hn
    | 1, 0 => simpa using And.intro (Ne.symm hn.1) (Ne.symm hn.2)
  · intro covered ⟨pick,h⟩
    have blocked := covered (pick 0) (pick 1)
    have free := h 0 1 (by decide)
    simp only [leftRel, rightRel, coincides_iff, left, right, Bool.or_eq_true] at blocked
    exact blocked.elim free.1 free.2

/-- At size two the only obstruction, up to unused vertices, is an alternating four-cycle. -/
theorem obstruction_two {L R} (F : MatchingFamily 2 2 L R) :
    ¬ F.HasRainbowMatching ↔ SameSupports F 0 1 ∧ DisjointEdges F 0 1 := by
  rw [twoColors F, twoMatrices _ _ (leftIndependent F 0 1) (rightIndependent F 0 1)]
  simp only [BothSupports, BothDisjoint, SameSupports, DisjointEdges,
    leftRel, rightRel, coincides_iff, left, right, ne_eq, Prod.ext_iff]

private theorem diagonal {a : Rel 3 3} (h : ∀ i j, a i j = true → i = j) :
    a = diag (fun i => a i i) := by
  funext i j
  by_cases eq : i = j
  · simp [diag, eq]
  · simp only [diag, ite_eq_right eq]
    cases e : a i j
    · rfl
    · exact False.elim (eq (h i j e))

private theorem normalized_obstruction {L R} (F : MatchingFamily 3 3 L R)
    (h₁ : ∀ i j, leftRel F 0 1 i j = true → i = j)
    (h₂ : ∀ i j, leftRel F 0 2 i j = true → i = j) :
    ¬ F.HasRainbowMatching ↔ DoubledSixCycle F := by
  let a := leftRel F 0 1
  let b := leftRel F 0 2
  let c := leftRel F 1 2
  have hco : Consistent a b c := consistent_coincides _ _ _
  have e₁ := diagonal h₁
  have e₂ := diagonal h₂
  have hc : Consistent (diag (fun i => a i i)) (diag (fun i => b i i)) c := by
    rw [← e₁, ← e₂]
    exact hco
  have hz := threeMatrices (fun i => a i i) (fun i => b i i) _ _ _ _
    (leftIndependent F 1 2)
    (rightIndependent F 0 1) (rightIndependent F 0 2) (rightIndependent F 1 2)
    hc (consistent_coincides _ _ _)
  rw [← e₁, ← e₂] at hz
  rw [no_rainbow_iff_covered F, hz]
  simp only [DoubledSixCycle, BothSupports, BothEqual, BothDisjoint, SameSupports,
    DisjointEdges, SameEdges, leftRel, rightRel, coincides_iff, left, right, ne_eq, Prod.ext_iff]

private def reindex {n m L R} (F : MatchingFamily n m L R) (p : Fin n → Fin m → Fin m)
    (hp : ∀ c i j, i ≠ j → p c i ≠ p c j) : MatchingFamily n m L R where
  edge c i := F.edge c (p c i)
  left_inj c i j h := F.left_inj _ _ _ (hp c i j h)
  right_inj c i j h := F.right_inj _ _ _ (hp c i j h)

private theorem reindex_rainbow {n m L R} (F : MatchingFamily n m L R) p hp
    (hs : ∀ c i, ∃ j, p c j = i) :
    (reindex F p hp).HasRainbowMatching ↔ F.HasRainbowMatching := by
  constructor
  · rintro ⟨pick, h⟩
    exact ⟨fun c => p c (pick c), h⟩
  · rintro ⟨pick, h⟩
    let j c := (hs c (pick c)).choose
    have hj c : p c (j c) = pick c := (hs c (pick c)).choose_spec
    refine ⟨j, ?_⟩
    intro a b hn
    simpa only [reindex, hj] using h a b hn

private theorem indexes {m} (p q : Fin m → Fin m) (hp : ∀ i, ∃ j, p j = i)
    (hq : ∀ i, ∃ j, q j = i) (P : Fin m → Fin m → Prop) :
    (∀ i, ∃ j, P (p i) (q j)) ↔ ∀ i, ∃ j, P i j := by
  constructor
  · intro h i
    obtain ⟨i, rfl⟩ := hp i
    obtain ⟨j, hj⟩ := h i
    exact ⟨q j, hj⟩
  · intro h i
    obtain ⟨j, hj⟩ := h (p i)
    obtain ⟨j, rfl⟩ := hq j
    exact ⟨j, hj⟩

private theorem reindex_cycle {L R} (F : MatchingFamily 3 3 L R) p hp
    (hs : ∀ c i, ∃ j, p c j = i) :
    DoubledSixCycle (reindex F p hp) ↔ DoubledSixCycle F := by
  let G := reindex F p hp
  have supp (a b : Fin 3) : SameSupports G a b ↔ SameSupports F a b :=
    and_congr (indexes _ _ (hs a) (hs b) (fun i j => (F.edge a i).1 = (F.edge b j).1))
      (and_congr (indexes _ _ (hs a) (hs b) (fun i j => (F.edge a i).2 = (F.edge b j).2))
      (and_congr (indexes _ _ (hs b) (hs a) (fun j i => (F.edge a i).1 = (F.edge b j).1))
                 (indexes _ _ (hs b) (hs a) (fun j i => (F.edge a i).2 = (F.edge b j).2))))
  have same (a b : Fin 3) : SameEdges G a b ↔ SameEdges F a b :=
    and_congr (indexes _ _ (hs a) (hs b) (fun i j => F.edge a i = F.edge b j))
              (indexes _ _ (hs b) (hs a) (fun j i => F.edge a i = F.edge b j))
  have disj (a b : Fin 3) : DisjointEdges G a b ↔ DisjointEdges F a b := by
    constructor
    · intro h i j
      obtain ⟨i, rfl⟩ := hs a i
      obtain ⟨j, rfl⟩ := hs b j
      exact h i j
    · exact fun h i j => h _ _
  change DoubledSixCycle G ↔ _
  simp only [DoubledSixCycle, supp, same, disj]

/-- At size three the only obstruction, up to unused vertices, is a doubled six-cycle. -/
theorem obstruction_three {L R} (F : MatchingFamily 3 3 L R) :
    ¬ F.HasRainbowMatching ↔ DoubledSixCycle F := by
  obtain ⟨p, hp, ha⟩ := FiveAlign.align (left F 0) (left F 1)
    (F.left_inj 0) (F.left_inj 1) (Nat.le_refl _)
  obtain ⟨q, hq, hb⟩ := FiveAlign.align (left F 0) (left F 2)
    (F.left_inj 0) (F.left_inj 2) (Nat.le_refl _)
  let s : Fin 3 → Fin 3 → Fin 3 := fun c => match c with
    | 0 => id | 1 => p | 2 => q
  have hi : ∀ c i j, i ≠ j → s c i ≠ s c j := by
    intro c
    match c with
    | 0 => exact fun _ _ e => e
    | 1 => exact hp
    | 2 => exact hq
  have hs (c : Fin 3) := Left.fin_onto (p := s c) (fun {i j} he =>
    Classical.byContradiction fun hn => hi c i j hn he)
  let G := reindex F s hi
  have ha' (i j) (he : leftRel G 0 1 i j = true) : i = j :=
    Fin.ext (ha i j (of_decide_eq_true he)).symm
  have hb' (i j) (he : leftRel G 0 2 i j = true) : i = j :=
    Fin.ext (hb i j (of_decide_eq_true he)).symm
  rw [← reindex_rainbow F s hi hs, normalized_obstruction _ ha' hb', reindex_cycle F s hi hs]

end AharoniBerger.Solution
