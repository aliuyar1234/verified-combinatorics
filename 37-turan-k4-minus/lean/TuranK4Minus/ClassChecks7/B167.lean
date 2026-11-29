import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B167
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5344 : run (FastHost.check) 5344 4 = true := by decide +kernel
private theorem hosts5348 : run (FastHost.check) 5348 4 = true := by decide +kernel
private theorem hosts5352 : run (FastHost.check) 5352 4 = true := by decide +kernel
private theorem hosts5356 : run (FastHost.check) 5356 4 = true := by decide +kernel
private theorem hosts5360 : run (FastHost.check) 5360 4 = true := by decide +kernel
private theorem hosts5364 : run (FastHost.check) 5364 4 = true := by decide +kernel
private theorem hosts5368 : run (FastHost.check) 5368 4 = true := by decide +kernel
private theorem hosts5372 : run (FastHost.check) 5372 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5344 5376 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5344) (sound hosts5348)) (join (sound hosts5352) (sound hosts5356))) (join (join (sound hosts5360) (sound hosts5364)) (join (sound hosts5368) (sound hosts5372)))) : Span (FastHost.check) 5344 5376) i lo hi
end TuranK4Minus.ClassChecks7.B167
