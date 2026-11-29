import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B165
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5280 : run (FastHost.check) 5280 4 = true := by decide +kernel
private theorem hosts5284 : run (FastHost.check) 5284 4 = true := by decide +kernel
private theorem hosts5288 : run (FastHost.check) 5288 4 = true := by decide +kernel
private theorem hosts5292 : run (FastHost.check) 5292 4 = true := by decide +kernel
private theorem hosts5296 : run (FastHost.check) 5296 4 = true := by decide +kernel
private theorem hosts5300 : run (FastHost.check) 5300 4 = true := by decide +kernel
private theorem hosts5304 : run (FastHost.check) 5304 4 = true := by decide +kernel
private theorem hosts5308 : run (FastHost.check) 5308 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5280 5312 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5280) (sound hosts5284)) (join (sound hosts5288) (sound hosts5292))) (join (join (sound hosts5296) (sound hosts5300)) (join (sound hosts5304) (sound hosts5308)))) : Span (FastHost.check) 5280 5312) i lo hi
end TuranK4Minus.ClassChecks7.B165
