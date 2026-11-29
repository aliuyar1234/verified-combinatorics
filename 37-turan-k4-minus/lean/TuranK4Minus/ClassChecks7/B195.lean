import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B195
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6240 : run (FastHost.check) 6240 4 = true := by decide +kernel
private theorem hosts6244 : run (FastHost.check) 6244 4 = true := by decide +kernel
private theorem hosts6248 : run (FastHost.check) 6248 4 = true := by decide +kernel
private theorem hosts6252 : run (FastHost.check) 6252 4 = true := by decide +kernel
private theorem hosts6256 : run (FastHost.check) 6256 4 = true := by decide +kernel
private theorem hosts6260 : run (FastHost.check) 6260 4 = true := by decide +kernel
private theorem hosts6264 : run (FastHost.check) 6264 4 = true := by decide +kernel
private theorem hosts6268 : run (FastHost.check) 6268 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6240 6272 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6240) (sound hosts6244)) (join (sound hosts6248) (sound hosts6252))) (join (join (sound hosts6256) (sound hosts6260)) (join (sound hosts6264) (sound hosts6268)))) : Span (FastHost.check) 6240 6272) i lo hi
end TuranK4Minus.ClassChecks7.B195
