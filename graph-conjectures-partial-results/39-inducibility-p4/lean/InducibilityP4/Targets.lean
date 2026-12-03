import InducibilityP4.Defs

namespace InducibilityP4

/-- Exact all-orders blowup upper bound `I(P₄) ≤ p / q`:
    for every finite order `n` and every simple graph `G` on `Fin n`,
    `12 * G.p4DirectedCount / n^4 ≤ p / q`.
    Since balanced blowups preserve asymptotic `P₄`-density `12 * p4DirectedCount / n^4`,
    this finite-order bound is sharp (no `O(1/n)` loss) and immediately implies the
    standard asymptotic upper bound `Target_InducibilityP4_Asymptotic p q`. -/
def Target_InducibilityP4_AllOrders (p q : Nat) : Prop :=
  0 < q ∧ ∀ (n : Nat) (G : FinGraph n),
    q * (12 * G.p4DirectedCount) ≤ p * n ^ 4

/-- Standard asymptotic inducibility upper bound `I(P₄) ≤ p / q`:
    for every rational `a / b > p / q`, all sufficiently large graphs `G` on `n` vertices
    satisfy `ind(P₄, G) = (12 * G.p4DirectedCount) / (n*(n-1)*(n-2)*(n-3)) ≤ a / b`. -/
def Target_InducibilityP4_Asymptotic (p q : Nat) : Prop :=
  0 < q ∧ ∀ (a b : Nat), 0 < b → p * b < a * q →
    ∃ N : Nat, ∀ (n : Nat), N ≤ n → ∀ (G : FinGraph n),
      b * (12 * G.p4DirectedCount) ≤ a * (n * (n - 1) * (n - 2) * (n - 3))

/-- HEADLINE 13-YEAR ALL-TIME WORLD RECORD UPPER BOUND:
    Strictly beat Emil Vaughan's 2013 Flagmatic upper bound `I(P₄) ≤ 0.204513`
    (strictly below `20451 / 100000 = 0.20451`, removing any rounding ambiguity). -/
def Target_Beat_Vaughan2013 : Prop :=
  ∃ p q : Nat, 0 < q ∧ p * 100000 < 20451 * q ∧ Target_InducibilityP4_Asymptotic p q

/-- Stronger all-orders form of `Target_Beat_Vaughan2013`. -/
def Target_Beat_Vaughan2013_AllOrders : Prop :=
  ∃ p q : Nat, 0 < q ∧ p * 100000 < 20451 * q ∧ Target_InducibilityP4_AllOrders p q

/-- Landmark sub-0.2040 upper bound `I(P₄) ≤ 0.204`. -/
def Target_InducibilityP4_Sub0204 : Prop :=
  Target_InducibilityP4_AllOrders 204 1000

/-- Mega-landmark sub-0.2030 upper bound `I(P₄) ≤ 0.203`. -/
def Target_InducibilityP4_Sub0203 : Prop :=
  Target_InducibilityP4_AllOrders 203 1000

/-- Standard asymptotic inducibility lower bound `I(P₄) ≥ p / q`:
    for every rational `a / b < p / q`, every sufficiently large `n` admits an
    `n`-vertex graph `G` with `ind(P₄, G) ≥ a / b`. -/
def Target_InducibilityP4_Lower (p q : Nat) : Prop :=
  0 < q ∧ ∀ (a b : Nat), 0 < b → a * q < p * b →
    ∃ N : Nat, ∀ (n : Nat), N ≤ n → ∃ G : FinGraph n,
      a * (n * (n - 1) * (n - 2) * (n - 3)) ≤ b * (12 * G.p4DirectedCount)

/-- BONUS 11-YEAR ALL-TIME WORLD RECORD LOWER BOUND:
    Strictly beat Even-Zohar & Linial's 2015 lower bound `I(P₄) ≥ 1173 / 5824 ≈ 0.20140797`. -/
def Target_Beat_EvenZoharLinial2015 : Prop :=
  ∃ p q : Nat, 0 < q ∧ 1173 * q < p * 5824 ∧ Target_InducibilityP4_Lower p q

end InducibilityP4
