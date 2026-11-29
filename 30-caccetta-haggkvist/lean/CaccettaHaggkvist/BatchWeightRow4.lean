import CaccettaHaggkvist.BatchWeights6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem weightRow4 : (List.finRange 6).all (fun j => decide (keysOfOrders (unitGrid 4 j) = laneWeights 4 j)) = true := by decide +kernel

end CaccettaHaggkvist.Canon6
