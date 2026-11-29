import AharoniBerger.FivePadCases0
import AharoniBerger.FivePadCases1
import AharoniBerger.FivePadCases2
import AharoniBerger.FivePadCases3
import AharoniBerger.FivePadCases4
import AharoniBerger.FivePadCases5

namespace AharoniBerger.FiveObstBoards

private def catalogue : List (List Nat) := [
  [15,15,15,15,15],
  [7,11,13,14,15,15],
  [7,11,12,15,15,15],
  [7,10,13,15,15,15],
  [7,9,14,15,15,15],
  [7,7,11,11,12,13,14],
  [7,7,11,11,12,12,15],
  [7,7,10,11,13,13,14],
  [7,7,10,11,12,13,15],
  [7,7,10,10,13,13,15],
  [7,7,9,11,13,14,14],
  [7,7,9,11,12,14,15],
  [7,7,9,10,13,14,15],
  [7,7,9,10,12,15,15],
  [7,7,9,9,14,14,15],
  [7,7,7,9,10,11,12,12],
  [7,7,7,9,10,10,12,13],
  [7,7,7,9,9,10,12,14],
  [6,11,13,15,15,15],
  [6,7,11,11,13,13,14],
  [6,7,11,11,12,13,15],
  [6,7,10,11,13,13,15],
  [6,6,11,11,13,13,15],
  [5,11,14,15,15,15],
  [5,7,11,11,13,14,14],
  [5,7,11,11,12,14,15],
  [5,7,9,11,14,14,15],
  [5,6,11,11,13,14,15],
  [5,6,11,11,12,15,15],
  [5,6,7,11,11,11,12,12],
  [5,6,6,11,11,11,12,13],
  [5,5,11,11,14,14,15],
  [5,5,6,11,11,11,12,14],
  [3,13,14,15,15,15],
  [3,7,11,13,13,14,14],
  [3,7,10,13,13,14,15],
  [3,7,9,13,14,14,15],
  [3,6,11,13,13,14,15],
  [3,6,10,13,13,15,15],
  [3,6,7,10,10,13,13,13],
  [3,6,6,10,11,13,13,13],
  [3,5,11,13,14,14,15],
  [3,5,9,14,14,15,15],
  [3,5,7,9,9,14,14,14],
  [3,5,5,9,11,14,14,14],
  [3,3,13,13,14,14,15],
  [3,3,6,10,13,13,13,14],
  [3,3,5,9,13,14,14,14]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem catalogue_exact : padShapes = catalogue := by decide

/-- Every padded board and every legal pair of auxiliary vertices has a
row-preserving vertex map to a checked terminal board. -/
theorem pad_maps (s : List Nat) (h : s ∈ padShapes) : HasMaps s := by
  rw [catalogue_exact] at h
  simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst s
  · exact padCase0
  · exact padCase1
  · exact padCase2
  · exact padCase3
  · exact padCase4
  · exact padCase5
  · exact padCase6
  · exact padCase7
  · exact padCase8
  · exact padCase9
  · exact padCase10
  · exact padCase11
  · exact padCase12
  · exact padCase13
  · exact padCase14
  · exact padCase15
  · exact padCase16
  · exact padCase17
  · exact padCase18
  · exact padCase19
  · exact padCase20
  · exact padCase21
  · exact padCase22
  · exact padCase23
  · exact padCase24
  · exact padCase25
  · exact padCase26
  · exact padCase27
  · exact padCase28
  · exact padCase29
  · exact padCase30
  · exact padCase31
  · exact padCase32
  · exact padCase33
  · exact padCase34
  · exact padCase35
  · exact padCase36
  · exact padCase37
  · exact padCase38
  · exact padCase39
  · exact padCase40
  · exact padCase41
  · exact padCase42
  · exact padCase43
  · exact padCase44
  · exact padCase45
  · exact padCase46
  · exact padCase47

end AharoniBerger.FiveObstBoards
