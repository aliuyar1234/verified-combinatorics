import TreePacking.Layout

namespace TreePacking.Obstructions

open Catalog

private abbrev Lab := Nat → Nat

-- Test an injection one vertex at a time from the largest index downwards. The callback sees
-- a completed labelling and can start the search for the next graph.
private def place (k m : Nat) (src dest : Pattern) (done : Lab → Bool) :
    Nat → Lab → Bool
  | 0, g => done g
  | i+1, g => (List.range m).any fun x =>
    ((List.range (k-(i+1))).all fun d =>
      let j := i+1+d
      (x != g j) && (!src i j || dest x (g j))) &&
    place k m src dest done i (fun a => if a=i then x else g a)

private theorem place_complete {k m i src dest done} (f : Lab) (le : i ≤ k)
    (bound : ∀ a, a < k → f a < m)
    (inj : ∀ a b, a < b → b < k → f a ≠ f b)
    (edges : ∀ a b, a < b → b < k → src a b = true → dest (f a) (f b) = true)
    (last : ∀ g, (∀ a, a < k → g a = f a) → done g = true)
    (g : Lab) (prev : ∀ a, i ≤ a → a < k → g a = f a) :
    place k m src dest done i g = true := by
  induction i generalizing g with
  | zero => exact last g (fun a h => prev a (Nat.zero_le _) h)
  | succ i ih =>
    apply List.any_eq_true.mpr
    refine ⟨f i,List.mem_range.mpr (bound i (by omega)),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · apply List.all_eq_true.mpr
      intro d hd
      have small := List.mem_range.mp hd
      have hb : i+1+d < k := by omega
      have p := prev (i+1+d) (by omega) hb
      have neq := inj i (i+1+d) (by omega) hb
      apply Bool.and_eq_true_iff.mpr
      refine ⟨bne_iff_ne.mpr (p ▸ neq), ?_⟩
      rw [p]
      cases hs : src i (i+1+d)
      · rfl
      · simp [edges i (i+1+d) (by omega) hb hs]
    · apply ih (by omega)
      intro a ha hk
      by_cases eq : a=i
      · simp [eq]
      · simp [eq,prev a (by omega) hk]

private def used (k : Nat) (src : Pattern) (f : Lab) (x y : Nat) :=
  (List.range k).any fun i => (f i == x) &&
    (List.range k).any fun j => (f j == y) && src i j

private def possible (k l m : Nat) (src residual host : Pattern) : Bool :=
  place k m src host (fun f =>
    place l m residual (fun x y => host x y && !used k src f x y)
      (fun _ => true) l (fun _ => 0)) k (fun _ => 0)

/-- Two labelled graphs embed into the same host with disjoint edge images. -/
def Splits (k l m : Nat) (src residual host : Pattern) : Prop :=
  ∃ (f : Fin k → Fin m) (g : Fin l → Fin m),
    (∀ a b, f a = f b → a=b) ∧ (∀ a b, g a = g b → a=b) ∧
    (∀ a b : Fin k, src a b = true → host (f a) (f b) = true) ∧
    (∀ a b : Fin l, residual a b = true → host (g a) (g b) = true) ∧
    ∀ (a b : Fin k) (x y : Fin l), src a b = true → residual x y = true →
      ¬ ((f a = g x ∧ f b = g y) ∨ (f a = g y ∧ f b = g x))

private theorem possible_of_splits {k l m src residual host} (s : Splits k l m src residual host) :
    possible k l m src residual host = true := by
  obtain ⟨f,g,fi,gi,fe,ge,dis⟩ := s
  let fn (i : Nat) := if h : i < k then (f ⟨i,h⟩).val else 0
  let gn (i : Nat) := if h : i < l then (g ⟨i,h⟩).val else 0
  unfold possible
  apply place_complete fn (Nat.le_refl _)
  · intro a ha; simp [fn,ha]
  · intro a b ab hb h
    have ha : a<k := by omega
    have eq := fi ⟨a,ha⟩ ⟨b,hb⟩ (Fin.ext (by simpa [fn,ha,hb] using h))
    exact (Nat.ne_of_lt ab) (congrArg Fin.val eq)
  · intro a b ab hb e
    have ha : a<k := by omega
    simpa [fn,ha,hb] using fe ⟨a,ha⟩ ⟨b,hb⟩ e
  · intro lab agrees
    apply place_complete gn (Nat.le_refl _)
    · intro a ha; simp [gn,ha]
    · intro a b ab hb h
      have ha : a<l := by omega
      have eq := gi ⟨a,ha⟩ ⟨b,hb⟩ (Fin.ext (by simpa [gn,ha,hb] using h))
      exact (Nat.ne_of_lt ab) (congrArg Fin.val eq)
    · intro a b ab hb e
      have ha : a<l := by omega
      have e' := ge ⟨a,ha⟩ ⟨b,hb⟩ e
      simp [gn,ha,hb,e']
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨i,hi,bi⟩ := List.any_eq_true.mp bad
      obtain ⟨xi,rest⟩ := Bool.and_eq_true_iff.mp bi
      obtain ⟨j,hj,bj⟩ := List.any_eq_true.mp rest
      obtain ⟨xj,edge⟩ := Bool.and_eq_true_iff.mp bj
      have h₁ := List.mem_range.mp hi
      have h₂ := List.mem_range.mp hj
      apply dis ⟨i,h₁⟩ ⟨j,h₂⟩ ⟨a,ha⟩ ⟨b,hb⟩ edge e
      exact Or.inl ⟨Fin.ext (by simpa [agrees i h₁,fn,h₁] using eq_of_beq xi),
             Fin.ext (by simpa [agrees j h₂,fn,h₂] using eq_of_beq xj)⟩
    · intros; rfl
    · omega
  · omega

def halfEdge (n : Nat) (a b : Nat) := (a != b) && decide (n-1 ≤ a+b)

private def edgeMask (a b : Nat) := 1 <<< (16 * min a b + max a b)

-- The two degree-three vertices are 5 and 6. Vertex 4 joins them.
def sevenTree := bitEdge (edgeMask 0 5 ||| edgeMask 1 5 ||| edgeMask 5 4 |||
  edgeMask 4 6 ||| edgeMask 6 2 ||| edgeMask 6 3)

-- A centre with three branches of lengths 3, 3, and 1.
def eightTree := bitEdge (edgeMask 7 6 ||| edgeMask 6 4 ||| edgeMask 4 1 |||
  edgeMask 7 5 ||| edgeMask 5 3 ||| edgeMask 3 0 ||| edgeMask 7 2)

def sevenGraph : FinGraph 7 where
  adj a b := sevenTree a b
  loopless := by decide +kernel
  symm := by decide +kernel

def eightGraph : FinGraph 8 where
  adj a b := eightTree a b
  loopless := by decide +kernel
  symm := by decide +kernel

private def distDecision {n} (g : FinGraph n) :
    (d : Nat) → (u v : Fin n) → Decidable (g.DistAtMost d u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | d+1, u, v =>
    letI (a b : Fin n) : Decidable (g.DistAtMost d a b) := distDecision g d a b
    inferInstanceAs (Decidable (g.DistAtMost d u v ∨ ∃ w : Fin n,
      g.adj u w = true ∧ g.DistAtMost d w v))

private instance {n} (g : FinGraph n) (d : Nat) (u v : Fin n) : Decidable (g.DistAtMost d u v) :=
  distDecision g d u v

private theorem reachOfDistance {n} (g : FinGraph n) (d : Nat) (u v : Fin n)
    (h : g.DistAtMost d u v) : g.Reach u v := by
  induction d generalizing u with
  | zero => change u = v at h; subst v; exact .refl u
  | succ d ih =>
    rcases h with h | ⟨w,e,hw⟩
    · exact ih u h
    · exact .step e (ih w hw)

theorem sevenProfile : sevenGraph.IsTree ∧ sevenGraph.IsCaterpillar ∧
    sevenGraph.DiamAtMost 4 ∧ sevenGraph.MaxDegAtMost 3 ∧ sevenGraph.leafCount = 4 := by
  have hd : sevenGraph.DiamAtMost 4 := by unfold FinGraph.DiamAtMost; decide +kernel
  refine ⟨⟨fun u v => reachOfDistance sevenGraph 4 u v (hd u v), by decide +kernel⟩,
    ?_, hd, ?_, by decide +kernel⟩
  · unfold FinGraph.IsCaterpillar; decide +kernel
  · unfold FinGraph.MaxDegAtMost; decide +kernel

theorem eightProfile : eightGraph.IsTree ∧ eightGraph.leafCount = 3 := by
  have hd : eightGraph.DiamAtMost 6 := by unfold FinGraph.DiamAtMost; decide +kernel
  exact ⟨⟨fun u v => reachOfDistance eightGraph 6 u v (hd u v), by decide +kernel⟩,
    by decide +kernel⟩

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sevenObstruction : ¬ Splits 7 5 7 sevenTree (halfEdge 5) (halfEdge 7) := by
  intro h
  have no : possible 7 5 7 sevenTree (halfEdge 5) (halfEdge 7) = false := by decide +kernel
  have yes := possible_of_splits h
  simp [no] at yes

theorem eightObstruction : ¬ Splits 8 6 8 eightTree (halfEdge 6) (halfEdge 8) := by
  intro h
  have no : possible 8 6 8 eightTree (halfEdge 6) (halfEdge 8) = false := by decide +kernel
  have yes := possible_of_splits h
  simp [no] at yes

end TreePacking.Obstructions
