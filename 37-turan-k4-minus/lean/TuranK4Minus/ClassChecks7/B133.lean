import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B133
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4256 : run (FastHost.check) 4256 4 = true := by decide +kernel
private theorem hosts4260 : run (FastHost.check) 4260 4 = true := by decide +kernel
private theorem hosts4264 : run (FastHost.check) 4264 4 = true := by decide +kernel
private theorem hosts4268 : run (FastHost.check) 4268 4 = true := by decide +kernel
private theorem hosts4272 : run (FastHost.check) 4272 4 = true := by decide +kernel
private theorem hosts4276 : run (FastHost.check) 4276 4 = true := by decide +kernel
private theorem hosts4280 : run (FastHost.check) 4280 4 = true := by decide +kernel
private theorem hosts4284 : run (FastHost.check) 4284 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4256 4288 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4256) (sound hosts4260)) (join (sound hosts4264) (sound hosts4268))) (join (join (sound hosts4272) (sound hosts4276)) (join (sound hosts4280) (sound hosts4284)))) : Span (FastHost.check) 4256 4288) i lo hi
end TuranK4Minus.ClassChecks7.B133
