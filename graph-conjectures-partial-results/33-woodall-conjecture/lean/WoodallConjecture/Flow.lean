import WoodallConjecture.Targets
import Std

namespace WoodallConjecture

/-- The labelled arcs leaving a shore. -/
def FinMultiDigraph.leaving {n m} (D : FinMultiDigraph n m) (S : Fin n → Bool) :=
  (List.finRange m).filter (fun a => S (D.src a) && !S (D.dst a))

/-- A set that hits every nonempty dicut at least q times. -/
def FinMultiDigraph.MultiHit {n m} (D : FinMultiDigraph n m) (q : Nat) (J : Fin m → Bool) :=
  ∀ S, D.IsDicutSet S → q ≤ (D.leaving S).countP J

/-- Signed integer flow, using cut conservation and the input arc orientations. -/
def FinMultiDigraph.SixFlow {n m} (D : FinMultiDigraph n m) (f : Fin m → Int) : Prop :=
  (∀ a, f a ≠ 0 ∧ -5 ≤ f a ∧ f a ≤ 5) ∧
  ∀ S, ((D.leaving S).map f).sum = ((D.leaving (fun v => !S v)).map f).sum

private theorem sign_bound {α} (f : α → Int) (L : List α)
    (bounded : ∀ a, f a ≠ 0 ∧ -5 ≤ f a ∧ f a ≤ 5) :
    (L.length : Int) ≤ 6 * (L.countP (fun a => decide (0 < f a)) : Int) - (L.map f).sum ∧
    (L.length : Int) ≤ 6 * (L.countP (fun a => !decide (0 < f a)) : Int) + (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := bounded a
    by_cases pos : 0 < f a <;> simp [pos, Int.natCast_succ] <;> omega

/-- The integer cut bound is enough at 13: both signs occur at least three times.
This checks the integer six-flow specialization of the cut-balancing argument. -/
theorem sixFlow_split_at_thirteen {n m} (D : FinMultiDigraph n m) (minCut : D.MinDicutAtLeast 13)
    {f} (flow : D.SixFlow f) :
    ∃ J, D.MultiHit 3 J ∧ D.MultiHit 3 (fun a => !J a) := by
  let J := fun a => decide (0 < f a)
  have both (S) (cut : D.IsDicutSet S) :
      3 ≤ (D.leaving S).countP J ∧ 3 ≤ (D.leaving S).countP (fun a => !J a) := by
    have empty : D.leaving (fun v => !S v) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a _
      have := cut.2 a
      simp_all
    have conserved := flow.2 S
    rw [empty] at conserved
    simp at conserved
    have bound := sign_bound f (D.leaving S) flow.1
    have size : 13 ≤ (D.leaving S).length := minCut S cut
    dsimp [J]
    omega
  exact ⟨J, fun S hs => (both S hs).1, fun S hs => (both S hs).2⟩

/-- A two-way classification of dicuts (in a connected graph one may use root
membership). For either side separately a triple cover can be split into
three disjoint sets meeting every dicut on that side. -/
def FinMultiDigraph.OneSidePacking {n m} (D : FinMultiDigraph n m) : Prop :=
  ∃ side : (Fin n → Bool) → Bool, ∀ (b : Bool) (J : Fin m → Bool), D.MultiHit 3 J →
    ∃ C : Fin 3 → Fin m → Bool,
      (∀ i a, C i a = true → J a = true) ∧
      (∀ i j a, i ≠ j → C i a = true → C j a = false) ∧
      ∀ i S, D.IsDicutSet S → side S = b →
        ∃ a, C i a = true ∧ S (D.src a) = true ∧ S (D.dst a) = false

/-- Conditional assembly of the bounded-threshold proof. The six-flow existence
and the one-sided rooted branching theorem are separate inputs. -/
theorem three_at_thirteen_of_flow_and_oneSide {n m} (D : FinMultiDigraph n m)
    (minCut : D.MinDicutAtLeast 13) {f} (flow : D.SixFlow f)
    (rooted : D.OneSidePacking) : D.HasDisjointDijoins 3 := by
  obtain ⟨J, pos, neg⟩ := sixFlow_split_at_thirteen D minCut flow
  obtain ⟨side, split⟩ := rooted
  obtain ⟨P, psub, pdisj, phit⟩ := split true J pos
  obtain ⟨N, nsub, ndisj, nhit⟩ := split false _ neg
  refine ⟨fun i a => P i a || N i a, ?_, ?_⟩
  · intro i S cut
    cases h : side S with
    | true =>
      obtain ⟨a, ha, hs, ht⟩ := phit i S cut h
      exact ⟨a, by simp [ha], hs, ht⟩
    | false =>
      obtain ⟨a, ha, hs, ht⟩ := nhit i S cut h
      exact ⟨a, by simp [ha], hs, ht⟩
  · intro i j a ij
    have p := pdisj i j a ij
    have q := ndisj i j a ij
    have pi := psub i a
    have pj := psub j a
    have ni := nsub i a
    have nj := nsub j a
    cases J a <;> grind

end WoodallConjecture
