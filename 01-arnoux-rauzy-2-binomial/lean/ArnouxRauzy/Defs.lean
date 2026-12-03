/-
Canonical formal definitions for Problem 01:
The Lejeune–Rigo–Rosenfeld Conjecture (2020) on the 2-binomial complexity
of Arnoux–Rauzy words.

This module depends only on Lean 4 core (`Init`) so it builds instantaneously,
while downstream proof modules may import `Mathlib` freely.
-/

namespace ArnouxRauzy

/-- `wordBinom u v` counts the number of occurrences of `v` as a scattered
    subword (subsequence) of `u`, denoted `\binom{u}{v}` in combinatorics on words. -/
def wordBinom {α : Type u} [DecidableEq α] : List α → List α → Nat
  | _, [] => 1
  | [], _ :: _ => 0
  | a :: u, b :: v =>
    (if a = b then wordBinom u v else 0) + wordBinom u (b :: v)

/-- Two finite words `u` and `v` are `k`-binomially equivalent (`u ~_k v`)
    iff `wordBinom u x = wordBinom v x` for every word `x` of length `≤ k`. -/
def BinomEquiv {α : Type u} [DecidableEq α] (k : Nat) (u v : List α) : Prop :=
  ∀ x : List α, x.length ≤ k → wordBinom u x = wordBinom v x

/-- Left Arnoux–Rauzy morphism `L_a` on alphabet `Fin d`:
    `L_a(a) = [a]` and `L_a(b) = [a, b]` for `b ≠ a`. -/
def arMorph {d : Nat} (a : Fin d) (w : List (Fin d)) : List (Fin d) :=
  w.flatMap fun b => if b = a then [a] else [a, b]

/-- Composition of left Arnoux–Rauzy morphisms `L_{a_0} ∘ ... ∘ L_{a_{m-1}}`
    applied to `w`, given directive prefix `[a_0, ..., a_{m-1}]`. -/
def arCompose {d : Nat} : List (Fin d) → List (Fin d) → List (Fin d)
  | [], w => w
  | a :: ds, w => arMorph a (arCompose ds w)

/-- A directive sequence `Δ : Nat → Fin d` is valid for an Arnoux–Rauzy word
    iff every letter `c : Fin d` appears infinitely often in `Δ`. -/
def ValidDirective {d : Nat} (Δ : Nat → Fin d) : Prop :=
  ∀ (c : Fin d) (N : Nat), ∃ m : Nat, N ≤ m ∧ Δ m = c

/-- Finite prefix `P_m(Δ) = (L_{Δ 0} ∘ ... ∘ L_{Δ (m-1)}) [Δ m]` of the
    S-adic Arnoux–Rauzy word directed by `Δ`. -/
def arPrefix {d : Nat} (Δ : Nat → Fin d) (m : Nat) : List (Fin d) :=
  arCompose ((List.range m).map Δ) [Δ m]

/-- `u` is a factor of the Arnoux–Rauzy word directed by `Δ` iff `u` occurs
    as a contiguous infix of some finite prefix `arPrefix Δ m`. -/
def IsARFactor {d : Nat} (Δ : Nat → Fin d) (u : List (Fin d)) : Prop :=
  ∃ m : Nat, u <:+: arPrefix Δ m

/-- Contiguous factor predicate for an arbitrary infinite word `w : Nat → Fin d`. -/
def IsWordFactor {d : Nat} (w : Nat → Fin d) (u : List (Fin d)) : Prop :=
  ∃ i : Nat, List.ofFn (fun j : Fin u.length => w (i + j.1)) = u

/-- Combinatorial characterization of Arnoux–Rauzy infinite words (1991):
    reversal closure, unique right-special factor of each length (with `d` extensions),
    and unique left-special factor of each length (with `d` extensions). -/
def IsCombinatorialAR {d : Nat} (w : Nat → Fin d) : Prop :=
  (∀ u : List (Fin d), IsWordFactor w u → IsWordFactor w u.reverse) ∧
  (∀ n : Nat, ∃ r : List (Fin d),
    (r.length = n ∧ IsWordFactor w r ∧ ∀ a : Fin d, IsWordFactor w (r ++ [a])) ∧
    (∀ r' : List (Fin d),
      (r'.length = n ∧ IsWordFactor w r' ∧ ∀ a : Fin d, IsWordFactor w (r' ++ [a])) → r' = r)) ∧
  (∀ n : Nat, ∃ l : List (Fin d),
    (l.length = n ∧ IsWordFactor w l ∧ ∀ a : Fin d, IsWordFactor w (a :: l)) ∧
    (∀ l' : List (Fin d),
      (l'.length = n ∧ IsWordFactor w l' ∧ ∀ a : Fin d, IsWordFactor w (a :: l')) → l' = l))

@[simp] theorem arMorph_nil {d : Nat} (a : Fin d) :
    arMorph a [] = [] := rfl

@[simp] theorem arMorph_cons {d : Nat} (a b : Fin d) (w : List (Fin d)) :
    arMorph a (b :: w) = (if b = a then [a] else [a, b]) ++ arMorph a w := rfl

theorem arMorph_append {d : Nat} (a : Fin d) (u v : List (Fin d)) :
    arMorph a (u ++ v) = arMorph a u ++ arMorph a v := by
  simp [arMorph, List.flatMap_append]

theorem arCompose_append {d : Nat} (ds₁ ds₂ w : List (Fin d)) :
    arCompose (ds₁ ++ ds₂) w = arCompose ds₁ (arCompose ds₂ w) := by
  induction ds₁ with
  | nil => rfl
  | cons a ds ih => simp [arCompose, ih]

theorem arMorph_prefix {d : Nat} (a : Fin d) {u v : List (Fin d)} (h : u <+: v) :
    arMorph a u <+: arMorph a v := by
  rcases h with ⟨t, rfl⟩
  exact ⟨arMorph a t, (arMorph_append a u t).symm⟩

theorem arCompose_prefix {d : Nat} (ds : List (Fin d)) {u v : List (Fin d)} (h : u <+: v) :
    arCompose ds u <+: arCompose ds v := by
  induction ds with
  | nil => exact h
  | cons a ds ih => exact arMorph_prefix a ih

/-- Sanity check: the S-adic prefixes `arPrefix Δ m` form a monotone prefix chain. -/
theorem arPrefix_prefix_succ {d : Nat} (Δ : Nat → Fin d) (m : Nat) :
    arPrefix Δ m <+: arPrefix Δ (m + 1) := by
  have hhead : [Δ m] <+: arMorph (Δ m) [Δ (m + 1)] := by
    by_cases h : Δ (m + 1) = Δ m
    · simp [arMorph, h]
    · simp [arMorph, h]
  have hcomp :
      arCompose ((List.range m).map Δ) [Δ m] <+:
        arCompose ((List.range m).map Δ) (arMorph (Δ m) [Δ (m + 1)]) :=
    arCompose_prefix _ hhead
  simpa [arPrefix, List.range_succ, List.map_append, arCompose_append, arCompose] using hcomp

end ArnouxRauzy
