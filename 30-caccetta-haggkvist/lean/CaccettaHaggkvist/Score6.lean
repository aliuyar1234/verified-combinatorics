import CaccettaHaggkvist.Symmetry6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate

def slice (g : Matrix) (positions : List Nat) : Matrix :=
  positions.map fun i => positions.map (cell g i)

structure Gram where
  rank : Nat
  coeff : Nat → Nat → Nat → Int
  dot : Nat → Nat → Nat → Int
  correct : ∀ t i j, dot t i j =
    s (List.range rank) (fun k => coeff t i k * coeff t j k)

structure GramFeatures where
  zero : Gram
  two : Gram
  four : Gram
  flag0 : Matrix → Nat
  type2 : Matrix → Nat
  flag2 : Matrix → Nat
  type4 : Matrix → Nat
  flag4 : Matrix → Nat

def gramScore (c : GramFeatures) (g : Matrix) : Int :=
  c.zero.dot 0 (c.flag0 (slice g [0,1,2])) (c.flag0 (slice g [3,4,5])) +
  c.two.dot (c.type2 (slice g [0,1])) (c.flag2 (slice g [0,1,2,3]))
    (c.flag2 (slice g [0,1,4,5])) +
  c.four.dot (c.type4 (slice g [0,1,2,3])) (c.flag4 (slice g [0,1,2,3,4]))
    (c.flag4 (slice g [0,1,2,3,5]))

theorem gram_nonneg {n} (G : OrientedGraph n) (l : List (Fin n)) (c : GramFeatures) :
    0 ≤ sampleTotal l (fun xs => gramScore c (sampled G xs)) := by
  let f₀ (k) (a b v : Fin n) := c.zero.coeff 0 (c.flag0 (sampled G [a,b,v])) k
  let f₂ (k) (a b d e : Fin n) := c.two.coeff (c.type2 (sampled G [a,b]))
    (c.flag2 (sampled G [a,b,d,e])) k
  let f₄ (k) (a b d e v : Fin n) := c.four.coeff (c.type4 (sampled G [a,b,d,e]))
    (c.flag4 (sampled G [a,b,d,e,v])) k
  have h₀ := total6_rows l (List.range c.zero.rank)
    (fun k a b v d e z => f₀ k a b v * f₀ k d e z)
    (fun k _ => total6_square0 l (f₀ k))
  have h₂ := total6_rows l (List.range c.two.rank)
    (fun k a b v d e z => f₂ k a b v d * f₂ k a b e z)
    (fun k _ => total6_square2 l (f₂ k))
  have h₄ := total6_rows l (List.range c.four.rank)
    (fun k a b v d e z => f₄ k a b v d e * f₄ k a b v d z)
    (fun k _ => total6_square4 l (f₄ k))
  unfold sampleTotal gramScore
  simp only [c.zero.correct, c.two.correct, c.four.correct, total6_add]
  exact Int.add_nonneg (Int.add_nonneg h₀ h₂) h₄

structure WRow where
  parents : List (Fin 5)
  witness : Fin 5
  weight : Nat

structure LinearFeatures where
  degree : Matrix → List (Fin 5 × Int)
  witnessed : Matrix → List WRow

def active (g : Matrix) (r : WRow) : Bool :=
  !r.parents.isEmpty && r.parents.all (fun i => i == r.witness || cell g i r.witness == .f)

def localValue (p q : Nat) (outgoing incoming : Fin 5 → Bool) (r : WRow) : Int :=
  if r.parents.all outgoing then 0
  else (q : Int) * indicator (r.parents.all (fun i => !(incoming i))) - p

def linValue (c : LinearFeatures) (p q : Nat) (g : Matrix)
    (outgoing incoming : Fin 5 → Bool) : Int :=
  s (c.degree g) (fun (i,m) => m * ((q : Int) * indicator (outgoing i) - p)) +
  s (c.witnessed g) (fun r => if active g r then
    (r.weight : Int) * localValue p q outgoing incoming r else 0)

def linScore (c : LinearFeatures) (p q : Nat) (g : Matrix) : Int :=
  linValue c p q (slice g [0,1,2,3,4]) (fun i => cell g i 5 == .f) (fun i => cell g 5 i == .f)

private theorem rel_bool {n} (G : OrientedGraph n) (a b : Fin n) :
    (rel G a b == .f) = G.arc a b := by
  apply Bool.eq_iff_iff.mpr
  simp [rel_f]

private theorem rootCell {n} (G : OrientedGraph n) (root : Fin 5 → Fin n) (i j : Fin 5) :
    cell (sampled G ((List.finRange 5).map root)) i j = rel G (root i) (root j) := by
  simp [cell, sampled, List.getElem?_eq_getElem, i.isLt, j.isLt]

private theorem sum_zero (l : List α) : s l (fun _ => (0 : Int)) = 0 := by simp [s_const]
private theorem map_parents (xs : List (Fin 5)) (f : Fin 5 → α) (g : α → Bool) :
    (xs.map f).all g = xs.all (fun i => g (f i)) := by simp [List.all_map, Function.comp_def]

private theorem linear_last {n p q} (G : OrientedGraph n) (c : LinearFeatures)
    (reg : ∀ x, q * G.outDeg x = p*n)
    (witness : ∀ (parents : List (Fin n)), parents ≠ [] → ∀ w,
      (∀ t ∈ parents, t = w ∨ G.arc t w = true) →
      0 ≤ s (List.finRange n) (locTerm G p q parents))
    (root : Fin 5 → Fin n) :
    0 ≤ s (List.finRange n) (fun z => linValue c p q (sampled G ((List.finRange 5).map root))
      (fun i => G.arc (root i) z) (fun i => G.arc z (root i))) := by
  let g := sampled G ((List.finRange 5).map root)
  unfold linValue
  rw [s_add, s_comm, s_comm (List.finRange n)]
  apply Int.add_nonneg
  · apply s_nonneg; rintro ⟨i,m⟩
    rw [signed_degree_sum G reg]; exact Int.le_refl 0
  · apply s_nonneg; intro r
    by_cases ha : active g r = true
    · simp only [show active (sampled G ((List.finRange 5).map root)) r = true from ha, ↓reduceIte,
        s_mul]
      apply Int.mul_nonneg (by omega)
      have hw := Bool.and_eq_true_iff.mp ha
      have ne : r.parents ≠ [] := by intro he; simp [he] at hw
      have ord (i) (hi : i ∈ r.parents) : root i = root r.witness ∨
          G.arc (root i) (root r.witness) = true := by
        have hh := List.all_eq_true.mp hw.2 i hi
        rcases Bool.or_eq_true_iff.mp hh with h | h
        · exact Or.inl (congrArg root (beq_iff_eq.mp h))
        · apply Or.inr; apply (rel_f G _ _).mp
          simpa [g,rootCell] using (beq_iff_eq.mp h)
      have bound := witness (r.parents.map root) (by simpa using ne) (root r.witness)
        (by intro t ht; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht; exact ord i hi)
      change 0 ≤ s (List.finRange n) (fun z =>
        locTerm G p q (r.parents.map root) z) at bound
      simpa only [locTerm, inside, allowed, localValue, map_parents] using bound
    · simp [show active (sampled G ((List.finRange 5).map root)) r = false from Bool.eq_false_iff.mpr ha, sum_zero]

theorem linear_nonneg {n p q} (G : OrientedGraph n) (c : LinearFeatures)
    (reg : ∀ x, q * G.outDeg x = p*n)
    (witness : ∀ (parents : List (Fin n)), parents ≠ [] → ∀ w,
      (∀ t ∈ parents, t = w ∨ G.arc t w = true) →
      0 ≤ s (List.finRange n) (locTerm G p q parents)) :
    0 ≤ sampleTotal (List.finRange n) (fun xs => linScore c p q (sampled G xs)) := by
  apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro d
  apply s_nonneg; intro e; apply s_nonneg; intro f
  let vs := [a,b,d,e,f]
  let root (i : Fin 5) := vs[i.val]'(i.isLt)
  have h := linear_last G c reg witness root
  have eq (z : Fin n) :
      linScore c p q (sampled G [a,b,d,e,f,z]) =
      linValue c p q (sampled G ((List.finRange 5).map root))
        (fun i => G.arc (root i) z) (fun i => G.arc z (root i)) := by
    unfold linScore
    congr 1
    · funext i; rcases i with ⟨i,hi⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 => exact rel_bool G _ _
      | k+5 => omega
    · funext i; rcases i with ⟨i,hi⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 => exact rel_bool G _ _
      | k+5 => omega
  simpa only [eq] using h

def rawScore (grams : GramFeatures) (linear : LinearFeatures) (p q : Nat) (g : Matrix) : Int :=
  (120*q : Nat) * gramScore grams g + linScore linear p q g

theorem bound_of_classes {p q} (hq : 0 < q)
    (grams : GramFeatures) (linear : LinearFeatures)
    (steps : ∀ k < 6, ∀ i < tables.count k, ∀ e < 3^k, step tables k i e = true)
    (negative : ∀ i < tables.count 6,
      symmetricScore (rawScore grams linear p q) (tables.rep 6 i) < 0) :
    Target_CH_Oriented p q := by
  apply regular_witness_implies_target hq
  intro n hn G free reg witness
  let l := List.finRange n
  let raw := rawScore grams linear p q
  have hnneg : 0 ≤ sampleTotal l (fun xs => raw (sampled G xs)) := by
    unfold sampleTotal raw rawScore
    rw [total6_add, total6_mul]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (gram_nonneg G l grams))
      (linear_nonneg G linear reg witness)
  have hpos := total_symmetric_nonnegative G raw l hnneg
  have ne : l ≠ [] := by
    intro he
    have := congrArg List.length he
    simp [l] at this
    omega
  apply (Int.not_lt.mpr hpos)
  apply total6_neg l ne
  intro a b c d e z
  let xs := [a,b,c,d,e,z]
  obtain ⟨w,i,hi,hrep⟩ := canonical_sample G free tables (by rfl) (by decide) steps xs (Nat.le_refl 6)
  change sampled G (moves w xs) = tables.rep 6 i at hrep
  have h := negative i hi
  rw [← hrep, symmetric_moves G _ w xs (by rfl)] at h
  exact h

end CaccettaHaggkvist.Canon6
