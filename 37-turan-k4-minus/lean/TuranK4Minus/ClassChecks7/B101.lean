import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B101
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3232 : run (FastHost.check) 3232 4 = true := by decide +kernel
private theorem hosts3236 : run (FastHost.check) 3236 4 = true := by decide +kernel
private theorem hosts3240 : run (FastHost.check) 3240 4 = true := by decide +kernel
private theorem hosts3244 : run (FastHost.check) 3244 4 = true := by decide +kernel
private theorem hosts3248 : run (FastHost.check) 3248 4 = true := by decide +kernel
private theorem hosts3252 : run (FastHost.check) 3252 4 = true := by decide +kernel
private theorem hosts3256 : run (FastHost.check) 3256 4 = true := by decide +kernel
private theorem hosts3260 : run (FastHost.check) 3260 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3232 3264 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3232) (sound hosts3236)) (join (sound hosts3240) (sound hosts3244))) (join (join (sound hosts3248) (sound hosts3252)) (join (sound hosts3256) (sound hosts3260)))) : Span (FastHost.check) 3232 3264) i lo hi
end TuranK4Minus.ClassChecks7.B101
