import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B100
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3200 : run (FastHost.check) 3200 4 = true := by decide +kernel
private theorem hosts3204 : run (FastHost.check) 3204 4 = true := by decide +kernel
private theorem hosts3208 : run (FastHost.check) 3208 4 = true := by decide +kernel
private theorem hosts3212 : run (FastHost.check) 3212 4 = true := by decide +kernel
private theorem hosts3216 : run (FastHost.check) 3216 4 = true := by decide +kernel
private theorem hosts3220 : run (FastHost.check) 3220 4 = true := by decide +kernel
private theorem hosts3224 : run (FastHost.check) 3224 4 = true := by decide +kernel
private theorem hosts3228 : run (FastHost.check) 3228 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3200 3232 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3200) (sound hosts3204)) (join (sound hosts3208) (sound hosts3212))) (join (join (sound hosts3216) (sound hosts3220)) (join (sound hosts3224) (sound hosts3228)))) : Span (FastHost.check) 3200 3232) i lo hi
end TuranK4Minus.ClassChecks7.B100
