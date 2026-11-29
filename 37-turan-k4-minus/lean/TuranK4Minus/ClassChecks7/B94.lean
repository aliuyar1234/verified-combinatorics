import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B94
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3008 : run (FastHost.check) 3008 4 = true := by decide +kernel
private theorem hosts3012 : run (FastHost.check) 3012 4 = true := by decide +kernel
private theorem hosts3016 : run (FastHost.check) 3016 4 = true := by decide +kernel
private theorem hosts3020 : run (FastHost.check) 3020 4 = true := by decide +kernel
private theorem hosts3024 : run (FastHost.check) 3024 4 = true := by decide +kernel
private theorem hosts3028 : run (FastHost.check) 3028 4 = true := by decide +kernel
private theorem hosts3032 : run (FastHost.check) 3032 4 = true := by decide +kernel
private theorem hosts3036 : run (FastHost.check) 3036 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3008 3040 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3008) (sound hosts3012)) (join (sound hosts3016) (sound hosts3020))) (join (join (sound hosts3024) (sound hosts3028)) (join (sound hosts3032) (sound hosts3036)))) : Span (FastHost.check) 3008 3040) i lo hi
end TuranK4Minus.ClassChecks7.B94
