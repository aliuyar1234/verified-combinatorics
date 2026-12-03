import ArnouxRauzy.Defs

/-!
Statement of the Lejeune–Rigo–Rosenfeld Conjecture (2020).
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g., `Solution.lean`).
-/

namespace ArnouxRauzy

/-- **Lejeune–Rigo–Rosenfeld Conjecture (2020)**:
    In any Arnoux–Rauzy word over a `d`-letter alphabet (`d ≥ 2`),
    no two distinct factors are `2`-binomially equivalent.
    Equivalently, `b_{w,2}(n) = p_w(n)` for all `n`. -/
def LRRConjecture : Prop :=
  ∀ (d : Nat) (_hd : 2 ≤ d) (Δ : Nat → Fin d) (_hΔ : ValidDirective Δ)
    (u v : List (Fin d)),
    IsARFactor Δ u → IsARFactor Δ v → BinomEquiv 2 u v → u = v

/-- Equivalent combinatorial formulation over `IsCombinatorialAR`. -/
def LRRConjectureComb : Prop :=
  ∀ (d : Nat) (_hd : 2 ≤ d) (w : Nat → Fin d) (_hw : IsCombinatorialAR w)
    (u v : List (Fin d)),
    IsWordFactor w u → IsWordFactor w v → BinomEquiv 2 u v → u = v

end ArnouxRauzy
