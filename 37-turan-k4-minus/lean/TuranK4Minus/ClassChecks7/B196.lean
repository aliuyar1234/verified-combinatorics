import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B196
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6272 : run (FastHost.check) 6272 4 = true := by decide +kernel
private theorem hosts6276 : run (FastHost.check) 6276 4 = true := by decide +kernel
private theorem hosts6280 : run (FastHost.check) 6280 4 = true := by decide +kernel
private theorem hosts6284 : run (FastHost.check) 6284 4 = true := by decide +kernel
private theorem hosts6288 : run (FastHost.check) 6288 4 = true := by decide +kernel
private theorem hosts6292 : run (FastHost.check) 6292 4 = true := by decide +kernel
private theorem hosts6296 : run (FastHost.check) 6296 4 = true := by decide +kernel
private theorem hosts6300 : run (FastHost.check) 6300 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6272 6304 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6272) (sound hosts6276)) (join (sound hosts6280) (sound hosts6284))) (join (join (sound hosts6288) (sound hosts6292)) (join (sound hosts6296) (sound hosts6300)))) : Span (FastHost.check) 6272 6304) i lo hi
end TuranK4Minus.ClassChecks7.B196
