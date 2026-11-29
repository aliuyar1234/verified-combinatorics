import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B103
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3296 : run (FastHost.check) 3296 4 = true := by decide +kernel
private theorem hosts3300 : run (FastHost.check) 3300 4 = true := by decide +kernel
private theorem hosts3304 : run (FastHost.check) 3304 4 = true := by decide +kernel
private theorem hosts3308 : run (FastHost.check) 3308 4 = true := by decide +kernel
private theorem hosts3312 : run (FastHost.check) 3312 4 = true := by decide +kernel
private theorem hosts3316 : run (FastHost.check) 3316 4 = true := by decide +kernel
private theorem hosts3320 : run (FastHost.check) 3320 4 = true := by decide +kernel
private theorem hosts3324 : run (FastHost.check) 3324 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3296 3328 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3296) (sound hosts3300)) (join (sound hosts3304) (sound hosts3308))) (join (join (sound hosts3312) (sound hosts3316)) (join (sound hosts3320) (sound hosts3324)))) : Span (FastHost.check) 3296 3328) i lo hi
end TuranK4Minus.ClassChecks7.B103
