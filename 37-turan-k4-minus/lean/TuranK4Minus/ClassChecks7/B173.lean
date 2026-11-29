import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B173
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5536 : run (FastHost.check) 5536 4 = true := by decide +kernel
private theorem hosts5540 : run (FastHost.check) 5540 4 = true := by decide +kernel
private theorem hosts5544 : run (FastHost.check) 5544 4 = true := by decide +kernel
private theorem hosts5548 : run (FastHost.check) 5548 4 = true := by decide +kernel
private theorem hosts5552 : run (FastHost.check) 5552 4 = true := by decide +kernel
private theorem hosts5556 : run (FastHost.check) 5556 4 = true := by decide +kernel
private theorem hosts5560 : run (FastHost.check) 5560 4 = true := by decide +kernel
private theorem hosts5564 : run (FastHost.check) 5564 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5536 5568 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5536) (sound hosts5540)) (join (sound hosts5544) (sound hosts5548))) (join (join (sound hosts5552) (sound hosts5556)) (join (sound hosts5560) (sound hosts5564)))) : Span (FastHost.check) 5536 5568) i lo hi
end TuranK4Minus.ClassChecks7.B173
