import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B102
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3264 : run (FastHost.check) 3264 4 = true := by decide +kernel
private theorem hosts3268 : run (FastHost.check) 3268 4 = true := by decide +kernel
private theorem hosts3272 : run (FastHost.check) 3272 4 = true := by decide +kernel
private theorem hosts3276 : run (FastHost.check) 3276 4 = true := by decide +kernel
private theorem hosts3280 : run (FastHost.check) 3280 4 = true := by decide +kernel
private theorem hosts3284 : run (FastHost.check) 3284 4 = true := by decide +kernel
private theorem hosts3288 : run (FastHost.check) 3288 4 = true := by decide +kernel
private theorem hosts3292 : run (FastHost.check) 3292 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3264 3296 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3264) (sound hosts3268)) (join (sound hosts3272) (sound hosts3276))) (join (join (sound hosts3280) (sound hosts3284)) (join (sound hosts3288) (sound hosts3292)))) : Span (FastHost.check) 3264 3296) i lo hi
end TuranK4Minus.ClassChecks7.B102
