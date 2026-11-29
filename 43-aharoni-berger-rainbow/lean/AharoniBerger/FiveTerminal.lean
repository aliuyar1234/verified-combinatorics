import AharoniBerger.FiveTerminalsA
import AharoniBerger.FiveTerminalsB

namespace AharoniBerger.FiveTerminal
open FiveObstBoards

/-- Every terminal board excludes a four-row obstruction for arbitrary right vertices. -/
theorem good (s : List Nat) (h : s ∈ terminals) : Good s := by
  simp only [terminals, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact board0
  · exact board1
  · exact board2
  · exact board3
  · exact board4
  · exact board5
  · exact board6
  · exact board7
  · exact board8
  · exact board9

end AharoniBerger.FiveTerminal
