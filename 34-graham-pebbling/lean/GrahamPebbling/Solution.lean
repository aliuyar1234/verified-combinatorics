import GrahamPebbling.DirectTransfer
import GrahamPebbling.LemkeStar
import GrahamPebbling.Reserve
import GrahamPebbling.FactorSharp
import GrahamPebbling.StarFactor
import GrahamPebbling.RootWeights
import GrahamPebbling.FiberTransfer
import GrahamPebbling.Prism
import GrahamPebbling.AllRoots
import GrahamPebbling.Targets
import GrahamPebbling.Root22
import GrahamPebbling.Root54
import GrahamPebbling.Symmetry
import GrahamPebbling.Lower
import GrahamPebbling.TwoPebbling
import GrahamPebbling.Spanning

namespace GrahamPebbling

/-- The transposed (7,3) root has the same upper bound as (3,7). -/
theorem lemkeSquareRoot50 (C : Fin 64 → Nat) (mass : 64 ≤ totalPebbles C) :
    (lemke.cartesianProd lemke).RootSolvable C 50 :=
  transposeRootBound (r := 22) lemkeSquareRoot22 C mass

end GrahamPebbling
