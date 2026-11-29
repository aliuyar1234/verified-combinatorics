import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B160
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5120 : run (FastHost.check) 5120 4 = true := by decide +kernel
private theorem hosts5124 : run (FastHost.check) 5124 4 = true := by decide +kernel
private theorem hosts5128 : run (FastHost.check) 5128 4 = true := by decide +kernel
private theorem hosts5132 : run (FastHost.check) 5132 4 = true := by decide +kernel
private theorem hosts5136 : run (FastHost.check) 5136 4 = true := by decide +kernel
private theorem hosts5140 : run (FastHost.check) 5140 4 = true := by decide +kernel
private theorem hosts5144 : run (FastHost.check) 5144 4 = true := by decide +kernel
private theorem hosts5148 : run (FastHost.check) 5148 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5120 5152 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5120) (sound hosts5124)) (join (sound hosts5128) (sound hosts5132))) (join (join (sound hosts5136) (sound hosts5140)) (join (sound hosts5144) (sound hosts5148)))) : Span (FastHost.check) 5120 5152) i lo hi
end TuranK4Minus.ClassChecks7.B160
