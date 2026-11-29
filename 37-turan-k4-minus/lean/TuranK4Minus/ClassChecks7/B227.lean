import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B227
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7264 : run (FastHost.check) 7264 4 = true := by decide +kernel
private theorem hosts7268 : run (FastHost.check) 7268 4 = true := by decide +kernel
private theorem hosts7272 : run (FastHost.check) 7272 4 = true := by decide +kernel
private theorem hosts7276 : run (FastHost.check) 7276 4 = true := by decide +kernel
private theorem hosts7280 : run (FastHost.check) 7280 4 = true := by decide +kernel
private theorem hosts7284 : run (FastHost.check) 7284 4 = true := by decide +kernel
private theorem hosts7288 : run (FastHost.check) 7288 4 = true := by decide +kernel
private theorem hosts7292 : run (FastHost.check) 7292 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7264 7296 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7264) (sound hosts7268)) (join (sound hosts7272) (sound hosts7276))) (join (join (sound hosts7280) (sound hosts7284)) (join (sound hosts7288) (sound hosts7292)))) : Span (FastHost.check) 7264 7296) i lo hi
end TuranK4Minus.ClassChecks7.B227
