import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B97
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3104 : run (FastHost.check) 3104 4 = true := by decide +kernel
private theorem hosts3108 : run (FastHost.check) 3108 4 = true := by decide +kernel
private theorem hosts3112 : run (FastHost.check) 3112 4 = true := by decide +kernel
private theorem hosts3116 : run (FastHost.check) 3116 4 = true := by decide +kernel
private theorem hosts3120 : run (FastHost.check) 3120 4 = true := by decide +kernel
private theorem hosts3124 : run (FastHost.check) 3124 4 = true := by decide +kernel
private theorem hosts3128 : run (FastHost.check) 3128 4 = true := by decide +kernel
private theorem hosts3132 : run (FastHost.check) 3132 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3104 3136 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3104) (sound hosts3108)) (join (sound hosts3112) (sound hosts3116))) (join (join (sound hosts3120) (sound hosts3124)) (join (sound hosts3128) (sound hosts3132)))) : Span (FastHost.check) 3104 3136) i lo hi
end TuranK4Minus.ClassChecks7.B97
