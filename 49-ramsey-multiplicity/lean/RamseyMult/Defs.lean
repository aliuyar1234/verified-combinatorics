namespace RamseyMult

/-- Check whether the 4-clique `{a, b, c, d}` is monochromatic under edge 2-coloring `col`. -/
def isMonoK4 {n : Nat} (col : Fin n → Fin n → Bool) (a b c d : Fin n) : Bool :=
  let k := col a b
  col a c == k && col a d == k && col b c == k && col b d == k && col c d == k

/-- Number of unordered monochromatic `K₄` subgraphs in a 2-coloring `col` of `K_n`. -/
def monoK4Count (n : Nat) (col : Fin n → Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun accA a =>
    ((List.finRange n).filter (fun b => decide (a.val < b.val))).foldl (fun accB b =>
      ((List.finRange n).filter (fun c => decide (b.val < c.val))).foldl (fun accC c =>
        ((List.finRange n).filter (fun d => decide (c.val < d.val))).foldl (fun accD d =>
          if isMonoK4 col a b c d then accD + 1 else accD) accC) accB) accA) 0

/-- Check whether the 5-clique `{a, b, c, d, e}` is monochromatic under edge 2-coloring `col`. -/
def isMonoK5 {n : Nat} (col : Fin n → Fin n → Bool) (a b c d e : Fin n) : Bool :=
  let k := col a b
  col a c == k && col a d == k && col a e == k &&
  col b c == k && col b d == k && col b e == k &&
  col c d == k && col c e == k && col d e == k

/-- Number of unordered monochromatic `K₅` subgraphs in a 2-coloring `col` of `K_n`. -/
def monoK5Count (n : Nat) (col : Fin n → Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun accA a =>
    ((List.finRange n).filter (fun b => decide (a.val < b.val))).foldl (fun accB b =>
      ((List.finRange n).filter (fun c => decide (b.val < c.val))).foldl (fun accC c =>
        ((List.finRange n).filter (fun d => decide (c.val < d.val))).foldl (fun accD d =>
          ((List.finRange n).filter (fun e => decide (d.val < e.val))).foldl (fun accE e =>
            if isMonoK5 col a b c d e then accE + 1 else accE) accD) accC) accB) accA) 0

/-- Binomial coefficient `C(n, 4)`. -/
def choose4 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) * (n - 3) / 24

/-- Binomial coefficient `C(n, 5)`. -/
def choose5 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120

/-- Asymptotic Ramsey multiplicity upper bound `c₄ ≤ p / q`:
    for every `ε = 1 / M > 0`, for all sufficiently large `n`, there exists a symmetric
    2-edge-coloring of `K_n` with monochromatic `K₄` density at most `p / q + 1 / M`. -/
def RamseyMultUpper4 (p q : Nat) : Prop :=
  0 < q ∧
  ∀ M : Nat, 0 < M →
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      ∃ col : Fin n → Fin n → Bool,
        (∀ u v : Fin n, col u v = col v u) ∧
        monoK4Count n col * q * M ≤ (p * M + q) * choose4 n

/-- Asymptotic Ramsey multiplicity upper bound `c₅ ≤ p / q`. -/
def RamseyMultUpper5 (p q : Nat) : Prop :=
  0 < q ∧
  ∀ M : Nat, 0 < M →
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      ∃ col : Fin n → Fin n → Bool,
        (∀ u v : Fin n, col u v = col v u) ∧
        monoK5Count n col * q * M ≤ (p * M + q) * choose5 n

end RamseyMult
