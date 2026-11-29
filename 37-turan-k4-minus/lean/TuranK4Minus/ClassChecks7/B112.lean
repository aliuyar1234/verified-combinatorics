import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B112
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3584 : run (FastHost.check) 3584 4 = true := by decide +kernel
private theorem hosts3588 : run (FastHost.check) 3588 4 = true := by decide +kernel
private theorem hosts3592 : run (FastHost.check) 3592 4 = true := by decide +kernel
private theorem hosts3596 : run (FastHost.check) 3596 4 = true := by decide +kernel
private theorem hosts3600 : run (FastHost.check) 3600 4 = true := by decide +kernel
private theorem hosts3604 : run (FastHost.check) 3604 4 = true := by decide +kernel
private theorem hosts3608 : run (FastHost.check) 3608 4 = true := by decide +kernel
private theorem hosts3612 : run (FastHost.check) 3612 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3584 3616 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3584) (sound hosts3588)) (join (sound hosts3592) (sound hosts3596))) (join (join (sound hosts3600) (sound hosts3604)) (join (sound hosts3608) (sound hosts3612)))) : Span (FastHost.check) 3584 3616) i lo hi
end TuranK4Minus.ClassChecks7.B112
