import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B203
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6496 : run (FastHost.check) 6496 4 = true := by decide +kernel
private theorem hosts6500 : run (FastHost.check) 6500 4 = true := by decide +kernel
private theorem hosts6504 : run (FastHost.check) 6504 4 = true := by decide +kernel
private theorem hosts6508 : run (FastHost.check) 6508 4 = true := by decide +kernel
private theorem hosts6512 : run (FastHost.check) 6512 4 = true := by decide +kernel
private theorem hosts6516 : run (FastHost.check) 6516 4 = true := by decide +kernel
private theorem hosts6520 : run (FastHost.check) 6520 4 = true := by decide +kernel
private theorem hosts6524 : run (FastHost.check) 6524 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6496 6528 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6496) (sound hosts6500)) (join (sound hosts6504) (sound hosts6508))) (join (join (sound hosts6512) (sound hosts6516)) (join (sound hosts6520) (sound hosts6524)))) : Span (FastHost.check) 6496 6528) i lo hi
end TuranK4Minus.ClassChecks7.B203
