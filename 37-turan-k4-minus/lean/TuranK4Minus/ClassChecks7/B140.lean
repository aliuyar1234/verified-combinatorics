import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B140
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4480 : run (FastHost.check) 4480 4 = true := by decide +kernel
private theorem hosts4484 : run (FastHost.check) 4484 4 = true := by decide +kernel
private theorem hosts4488 : run (FastHost.check) 4488 4 = true := by decide +kernel
private theorem hosts4492 : run (FastHost.check) 4492 4 = true := by decide +kernel
private theorem hosts4496 : run (FastHost.check) 4496 4 = true := by decide +kernel
private theorem hosts4500 : run (FastHost.check) 4500 4 = true := by decide +kernel
private theorem hosts4504 : run (FastHost.check) 4504 4 = true := by decide +kernel
private theorem hosts4508 : run (FastHost.check) 4508 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4480 4512 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4480) (sound hosts4484)) (join (sound hosts4488) (sound hosts4492))) (join (join (sound hosts4496) (sound hosts4500)) (join (sound hosts4504) (sound hosts4508)))) : Span (FastHost.check) 4480 4512) i lo hi
end TuranK4Minus.ClassChecks7.B140
