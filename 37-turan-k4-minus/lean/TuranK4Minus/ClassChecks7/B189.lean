import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B189
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6048 : run (FastHost.check) 6048 4 = true := by decide +kernel
private theorem hosts6052 : run (FastHost.check) 6052 4 = true := by decide +kernel
private theorem hosts6056 : run (FastHost.check) 6056 4 = true := by decide +kernel
private theorem hosts6060 : run (FastHost.check) 6060 4 = true := by decide +kernel
private theorem hosts6064 : run (FastHost.check) 6064 4 = true := by decide +kernel
private theorem hosts6068 : run (FastHost.check) 6068 4 = true := by decide +kernel
private theorem hosts6072 : run (FastHost.check) 6072 4 = true := by decide +kernel
private theorem hosts6076 : run (FastHost.check) 6076 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6048 6080 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6048) (sound hosts6052)) (join (sound hosts6056) (sound hosts6060))) (join (join (sound hosts6064) (sound hosts6068)) (join (sound hosts6072) (sound hosts6076)))) : Span (FastHost.check) 6048 6080) i lo hi
end TuranK4Minus.ClassChecks7.B189
