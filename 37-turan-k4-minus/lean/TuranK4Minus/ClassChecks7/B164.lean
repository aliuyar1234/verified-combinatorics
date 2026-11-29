import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B164
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5248 : run (FastHost.check) 5248 4 = true := by decide +kernel
private theorem hosts5252 : run (FastHost.check) 5252 4 = true := by decide +kernel
private theorem hosts5256 : run (FastHost.check) 5256 4 = true := by decide +kernel
private theorem hosts5260 : run (FastHost.check) 5260 4 = true := by decide +kernel
private theorem hosts5264 : run (FastHost.check) 5264 4 = true := by decide +kernel
private theorem hosts5268 : run (FastHost.check) 5268 4 = true := by decide +kernel
private theorem hosts5272 : run (FastHost.check) 5272 4 = true := by decide +kernel
private theorem hosts5276 : run (FastHost.check) 5276 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5248 5280 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5248) (sound hosts5252)) (join (sound hosts5256) (sound hosts5260))) (join (join (sound hosts5264) (sound hosts5268)) (join (sound hosts5272) (sound hosts5276)))) : Span (FastHost.check) 5248 5280) i lo hi
end TuranK4Minus.ClassChecks7.B164
