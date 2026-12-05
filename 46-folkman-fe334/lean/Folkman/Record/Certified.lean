import Folkman.Record.NumericalChecks
import Folkman.Record.GroupSums
import Folkman.Record.LocalLower
import Folkman.Record.GraphReduction
import Folkman.Record.StructureFacts
import Folkman.Record.SeedProof
import Folkman.Record.Evidence.EvidenceTriangle
import Folkman.Record.Evidence.EvidenceRow
import Folkman.Record.Evidence.EvidenceCover
import Folkman.Record.Evidence.EvidenceEdge

namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit

private theorem tables : TableChecks := ⟨allRow, allTriangle, allCover⟩

private theorem graphTables : GraphDataValid where
  savedSeeds := savedSeeds
  edgeFacts := fun i hi => edge_of_seed i (allEdge i hi)
  triBounds := triBounds tables
  small := small tables
  owner := owner tables
  complete := complete tables
  sizes := sizes
  clearance := clearance

/-- The sparse physical matrix has 42,055 rows. -/
theorem matrix_positive (x : Nat → Int) : 0 ≤ form (List.range (13*n)) (matrix rows cls 49) x := by
  refine certificate n width bias scale eps floorBound 49 (2^49) rows cls raw sums pivot
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (small tables) ?_ (entries tables)
    (by decide) groupSums (fun i hi s => (numericalChecks i hi s).1) (fun i hi s => (numericalChecks i hi s).2)
    localLower (by decide) x
  exact energy_symmetric n nt tri slots adjust cls 49 (owner tables) (complete tables)

theorem certified_upper : FolkmanUpper order := upper graphTables matrix_positive

end Folkman.Solution.RoundTwo.Record
