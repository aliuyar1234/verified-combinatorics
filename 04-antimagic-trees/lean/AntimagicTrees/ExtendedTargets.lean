import AntimagicTrees.Defs

namespace AntimagicTrees

def Target_OddTrees_AtMostFourDeg2 : Prop :=
  ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∀ T : FinTree n, T.deg2Count ≤ 4 → IsEdgeGraceful T

def Target_AllTrees_AtMostFourDeg2 : Prop :=
  ∀ n : Nat, 3 ≤ n → ∀ T : FinTree n, T.deg2Count ≤ 4 → IsAntimagic T

end AntimagicTrees
