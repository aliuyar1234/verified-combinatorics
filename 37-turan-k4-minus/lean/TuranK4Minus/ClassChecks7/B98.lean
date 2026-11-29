import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B98
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3136 : run (FastHost.check) 3136 4 = true := by decide +kernel
private theorem hosts3140 : run (FastHost.check) 3140 4 = true := by decide +kernel
private theorem hosts3144 : run (FastHost.check) 3144 4 = true := by decide +kernel
private theorem hosts3148 : run (FastHost.check) 3148 4 = true := by decide +kernel
private theorem hosts3152 : run (FastHost.check) 3152 4 = true := by decide +kernel
private theorem hosts3156 : run (FastHost.check) 3156 4 = true := by decide +kernel
private theorem hosts3160 : run (FastHost.check) 3160 4 = true := by decide +kernel
private theorem hosts3164 : run (FastHost.check) 3164 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3136 3168 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3136) (sound hosts3140)) (join (sound hosts3144) (sound hosts3148))) (join (join (sound hosts3152) (sound hosts3156)) (join (sound hosts3160) (sound hosts3164)))) : Span (FastHost.check) 3136 3168) i lo hi
end TuranK4Minus.ClassChecks7.B98
