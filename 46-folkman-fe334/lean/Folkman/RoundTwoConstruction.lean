import Folkman.RoundTwoData

namespace Folkman.Solution.RoundTwo

private def deletedCoset (e : Nat) : List Nat := (List.range 13).flatMap fun i =>
  (List.range 5).map fun j => (53^(12*i+e)+157*j)%785

def deletedLabels := deletedCoset 0 ++ deletedCoset 4 ++ [0,157,314,471]
def deletedBits := deletedLabels.foldl (fun b v => b ||| (1 <<< v)) 0

theorem keepBits_eq_construction : keepBits = ((2^785-1) ^^^ deletedBits) := by decide +kernel

set_option maxRecDepth 16384 in
theorem labels_eq_construction :
    coordinates = ((List.range 785).filter (fun v => keepBits.testBit v)).toArray := by decide +kernel

end Folkman.Solution.RoundTwo
