import CaccettaHaggkvist.BatchWeightRow0
import CaccettaHaggkvist.BatchWeightRow1
import CaccettaHaggkvist.BatchWeightRow2
import CaccettaHaggkvist.BatchWeightRow3
import CaccettaHaggkvist.BatchWeightRow4
import CaccettaHaggkvist.BatchWeightRow5

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem weights_ok (i j : Fin 6) : keysOfOrders (unitGrid i j) = laneWeights i j := by
  rcases i with ⟨i,h⟩
  match i with
  | 0 => exact of_decide_eq_true (List.all_eq_true.mp weightRow0 j (by simp))
  | 1 => exact of_decide_eq_true (List.all_eq_true.mp weightRow1 j (by simp))
  | 2 => exact of_decide_eq_true (List.all_eq_true.mp weightRow2 j (by simp))
  | 3 => exact of_decide_eq_true (List.all_eq_true.mp weightRow3 j (by simp))
  | 4 => exact of_decide_eq_true (List.all_eq_true.mp weightRow4 j (by simp))
  | 5 => exact of_decide_eq_true (List.all_eq_true.mp weightRow5 j (by simp))
  | k+6 => omega
def fastKeys (m : Grid) := nsum (List.finRange 6) (fun i => nsum (List.finRange 6) (fun j => m i j * laneWeights i j))
theorem fastKeys_eq (m : Grid) : fastKeys m = keysOfOrders m := by
  rw [linear_cells keysLinear]; simp only [weights_ok]; rfl

end CaccettaHaggkvist.Canon6
