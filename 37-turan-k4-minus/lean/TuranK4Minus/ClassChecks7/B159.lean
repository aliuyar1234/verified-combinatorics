import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B159
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5088 : run (FastHost.check) 5088 4 = true := by decide +kernel
private theorem hosts5092 : run (FastHost.check) 5092 4 = true := by decide +kernel
private theorem hosts5096 : run (FastHost.check) 5096 4 = true := by decide +kernel
private theorem hosts5100 : run (FastHost.check) 5100 4 = true := by decide +kernel
private theorem hosts5104 : run (FastHost.check) 5104 4 = true := by decide +kernel
private theorem hosts5108 : run (FastHost.check) 5108 4 = true := by decide +kernel
private theorem hosts5112 : run (FastHost.check) 5112 4 = true := by decide +kernel
private theorem hosts5116 : run (FastHost.check) 5116 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5088 5120 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5088) (sound hosts5092)) (join (sound hosts5096) (sound hosts5100))) (join (join (sound hosts5104) (sound hosts5108)) (join (sound hosts5112) (sound hosts5116)))) : Span (FastHost.check) 5088 5120) i lo hi
end TuranK4Minus.ClassChecks7.B159
