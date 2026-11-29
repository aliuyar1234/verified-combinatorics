import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B190
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6080 : run (FastHost.check) 6080 4 = true := by decide +kernel
private theorem hosts6084 : run (FastHost.check) 6084 4 = true := by decide +kernel
private theorem hosts6088 : run (FastHost.check) 6088 4 = true := by decide +kernel
private theorem hosts6092 : run (FastHost.check) 6092 4 = true := by decide +kernel
private theorem hosts6096 : run (FastHost.check) 6096 4 = true := by decide +kernel
private theorem hosts6100 : run (FastHost.check) 6100 4 = true := by decide +kernel
private theorem hosts6104 : run (FastHost.check) 6104 4 = true := by decide +kernel
private theorem hosts6108 : run (FastHost.check) 6108 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6080 6112 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6080) (sound hosts6084)) (join (sound hosts6088) (sound hosts6092))) (join (join (sound hosts6096) (sound hosts6100)) (join (sound hosts6104) (sound hosts6108)))) : Span (FastHost.check) 6080 6112) i lo hi
end TuranK4Minus.ClassChecks7.B190
