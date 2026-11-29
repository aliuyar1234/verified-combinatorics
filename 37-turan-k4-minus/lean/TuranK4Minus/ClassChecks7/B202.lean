import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B202
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6464 : run (FastHost.check) 6464 4 = true := by decide +kernel
private theorem hosts6468 : run (FastHost.check) 6468 4 = true := by decide +kernel
private theorem hosts6472 : run (FastHost.check) 6472 4 = true := by decide +kernel
private theorem hosts6476 : run (FastHost.check) 6476 4 = true := by decide +kernel
private theorem hosts6480 : run (FastHost.check) 6480 4 = true := by decide +kernel
private theorem hosts6484 : run (FastHost.check) 6484 4 = true := by decide +kernel
private theorem hosts6488 : run (FastHost.check) 6488 4 = true := by decide +kernel
private theorem hosts6492 : run (FastHost.check) 6492 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6464 6496 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6464) (sound hosts6468)) (join (sound hosts6472) (sound hosts6476))) (join (join (sound hosts6480) (sound hosts6484)) (join (sound hosts6488) (sound hosts6492)))) : Span (FastHost.check) 6464 6496) i lo hi
end TuranK4Minus.ClassChecks7.B202
