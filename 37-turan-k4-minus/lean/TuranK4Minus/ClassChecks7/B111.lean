import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B111
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3552 : run (FastHost.check) 3552 4 = true := by decide +kernel
private theorem hosts3556 : run (FastHost.check) 3556 4 = true := by decide +kernel
private theorem hosts3560 : run (FastHost.check) 3560 4 = true := by decide +kernel
private theorem hosts3564 : run (FastHost.check) 3564 4 = true := by decide +kernel
private theorem hosts3568 : run (FastHost.check) 3568 4 = true := by decide +kernel
private theorem hosts3572 : run (FastHost.check) 3572 4 = true := by decide +kernel
private theorem hosts3576 : run (FastHost.check) 3576 4 = true := by decide +kernel
private theorem hosts3580 : run (FastHost.check) 3580 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3552 3584 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3552) (sound hosts3556)) (join (sound hosts3560) (sound hosts3564))) (join (join (sound hosts3568) (sound hosts3572)) (join (sound hosts3576) (sound hosts3580)))) : Span (FastHost.check) 3552 3584) i lo hi
end TuranK4Minus.ClassChecks7.B111
