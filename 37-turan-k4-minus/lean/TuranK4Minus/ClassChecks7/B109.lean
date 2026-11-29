import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B109
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3488 : run (FastHost.check) 3488 4 = true := by decide +kernel
private theorem hosts3492 : run (FastHost.check) 3492 4 = true := by decide +kernel
private theorem hosts3496 : run (FastHost.check) 3496 4 = true := by decide +kernel
private theorem hosts3500 : run (FastHost.check) 3500 4 = true := by decide +kernel
private theorem hosts3504 : run (FastHost.check) 3504 4 = true := by decide +kernel
private theorem hosts3508 : run (FastHost.check) 3508 4 = true := by decide +kernel
private theorem hosts3512 : run (FastHost.check) 3512 4 = true := by decide +kernel
private theorem hosts3516 : run (FastHost.check) 3516 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3488 3520 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3488) (sound hosts3492)) (join (sound hosts3496) (sound hosts3500))) (join (join (sound hosts3504) (sound hosts3508)) (join (sound hosts3512) (sound hosts3516)))) : Span (FastHost.check) 3488 3520) i lo hi
end TuranK4Minus.ClassChecks7.B109
