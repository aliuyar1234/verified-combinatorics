import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B110
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3520 : run (FastHost.check) 3520 4 = true := by decide +kernel
private theorem hosts3524 : run (FastHost.check) 3524 4 = true := by decide +kernel
private theorem hosts3528 : run (FastHost.check) 3528 4 = true := by decide +kernel
private theorem hosts3532 : run (FastHost.check) 3532 4 = true := by decide +kernel
private theorem hosts3536 : run (FastHost.check) 3536 4 = true := by decide +kernel
private theorem hosts3540 : run (FastHost.check) 3540 4 = true := by decide +kernel
private theorem hosts3544 : run (FastHost.check) 3544 4 = true := by decide +kernel
private theorem hosts3548 : run (FastHost.check) 3548 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3520 3552 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3520) (sound hosts3524)) (join (sound hosts3528) (sound hosts3532))) (join (join (sound hosts3536) (sound hosts3540)) (join (sound hosts3544) (sound hosts3548)))) : Span (FastHost.check) 3520 3552) i lo hi
end TuranK4Minus.ClassChecks7.B110
