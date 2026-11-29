import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B194
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6208 : run (FastHost.check) 6208 4 = true := by decide +kernel
private theorem hosts6212 : run (FastHost.check) 6212 4 = true := by decide +kernel
private theorem hosts6216 : run (FastHost.check) 6216 4 = true := by decide +kernel
private theorem hosts6220 : run (FastHost.check) 6220 4 = true := by decide +kernel
private theorem hosts6224 : run (FastHost.check) 6224 4 = true := by decide +kernel
private theorem hosts6228 : run (FastHost.check) 6228 4 = true := by decide +kernel
private theorem hosts6232 : run (FastHost.check) 6232 4 = true := by decide +kernel
private theorem hosts6236 : run (FastHost.check) 6236 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6208 6240 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6208) (sound hosts6212)) (join (sound hosts6216) (sound hosts6220))) (join (join (sound hosts6224) (sound hosts6228)) (join (sound hosts6232) (sound hosts6236)))) : Span (FastHost.check) 6208 6240) i lo hi
end TuranK4Minus.ClassChecks7.B194
