import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B99
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3168 : run (FastHost.check) 3168 4 = true := by decide +kernel
private theorem hosts3172 : run (FastHost.check) 3172 4 = true := by decide +kernel
private theorem hosts3176 : run (FastHost.check) 3176 4 = true := by decide +kernel
private theorem hosts3180 : run (FastHost.check) 3180 4 = true := by decide +kernel
private theorem hosts3184 : run (FastHost.check) 3184 4 = true := by decide +kernel
private theorem hosts3188 : run (FastHost.check) 3188 4 = true := by decide +kernel
private theorem hosts3192 : run (FastHost.check) 3192 4 = true := by decide +kernel
private theorem hosts3196 : run (FastHost.check) 3196 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3168 3200 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3168) (sound hosts3172)) (join (sound hosts3176) (sound hosts3180))) (join (join (sound hosts3184) (sound hosts3188)) (join (sound hosts3192) (sound hosts3196)))) : Span (FastHost.check) 3168 3200) i lo hi
end TuranK4Minus.ClassChecks7.B99
