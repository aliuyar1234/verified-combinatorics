import Folkman.Punctured

namespace Folkman.Solution.Punctured

private def powers (start : Nat) := (List.range 13).map fun i => 53^(12*i+start) % 785

private def deleted : List Nat := ((powers 0 ++ powers 5).flatMap fun p =>
  (List.range 5).map fun j => (p+157*j)%785)

private def excludedMask := deleted.foldl (fun mask i => mask ||| (1 <<< i)) 0

private theorem excludedMask_value : excludedMask = 19077501524526246660155026210806865624598210149913782822502638129707662999257613199769212952836717144351917052753559578378161936424323183927167951363311135629897941711627439747103584708611768402731996416767895481740196473454912286572610 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem coordinates_eq_construction :
    coordinates = ((List.range 785).filter (fun i => !excludedMask.testBit i)).toArray := by
  rw [excludedMask_value]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem steps_eq_construction :
    steps = (List.range 156).foldl (fun mask i => mask ||| (1 <<< (53^i % 785))) 0 := by
  decide +kernel

theorem apexNeighbors_eq_construction :
    apexNeighbors = ([0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19,
      21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43,
      45, 46, 48, 49, 51, 52, 54, 55, 57, 58, 60, 61, 63, 66, 69,
      201, 204, 207, 210, 213, 216, 219, 222, 225, 416, 419, 422, 630,
      642, 645] : List Nat).foldl (fun mask i => mask ||| (1 <<< i)) 0 := by
  decide +kernel

end Folkman.Solution.Punctured
