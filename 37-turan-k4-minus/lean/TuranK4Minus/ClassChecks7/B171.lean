import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B171
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5472 : run (FastHost.check) 5472 4 = true := by decide +kernel
private theorem hosts5476 : run (FastHost.check) 5476 4 = true := by decide +kernel
private theorem hosts5480 : run (FastHost.check) 5480 4 = true := by decide +kernel
private theorem hosts5484 : run (FastHost.check) 5484 4 = true := by decide +kernel
private theorem hosts5488 : run (FastHost.check) 5488 4 = true := by decide +kernel
private theorem hosts5492 : run (FastHost.check) 5492 4 = true := by decide +kernel
private theorem hosts5496 : run (FastHost.check) 5496 4 = true := by decide +kernel
private theorem hosts5500 : run (FastHost.check) 5500 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5472 5504 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5472) (sound hosts5476)) (join (sound hosts5480) (sound hosts5484))) (join (join (sound hosts5488) (sound hosts5492)) (join (sound hosts5496) (sound hosts5500)))) : Span (FastHost.check) 5472 5504) i lo hi
end TuranK4Minus.ClassChecks7.B171
