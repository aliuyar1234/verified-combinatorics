import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B96
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3072 : run (FastHost.check) 3072 4 = true := by decide +kernel
private theorem hosts3076 : run (FastHost.check) 3076 4 = true := by decide +kernel
private theorem hosts3080 : run (FastHost.check) 3080 4 = true := by decide +kernel
private theorem hosts3084 : run (FastHost.check) 3084 4 = true := by decide +kernel
private theorem hosts3088 : run (FastHost.check) 3088 4 = true := by decide +kernel
private theorem hosts3092 : run (FastHost.check) 3092 4 = true := by decide +kernel
private theorem hosts3096 : run (FastHost.check) 3096 4 = true := by decide +kernel
private theorem hosts3100 : run (FastHost.check) 3100 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3072 3104 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3072) (sound hosts3076)) (join (sound hosts3080) (sound hosts3084))) (join (join (sound hosts3088) (sound hosts3092)) (join (sound hosts3096) (sound hosts3100)))) : Span (FastHost.check) 3072 3104) i lo hi
end TuranK4Minus.ClassChecks7.B96
