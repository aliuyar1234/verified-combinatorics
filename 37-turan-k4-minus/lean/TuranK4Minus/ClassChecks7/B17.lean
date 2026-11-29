import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B17
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts544 : run (hostOK) 544 4 = true := by decide +kernel
private theorem hosts548 : run (hostOK) 548 4 = true := by decide +kernel
private theorem hosts552 : run (hostOK) 552 4 = true := by decide +kernel
private theorem hosts556 : run (hostOK) 556 4 = true := by decide +kernel
private theorem hosts560 : run (hostOK) 560 4 = true := by decide +kernel
private theorem hosts564 : run (hostOK) 564 4 = true := by decide +kernel
private theorem hosts568 : run (hostOK) 568 4 = true := by decide +kernel
private theorem hosts572 : run (hostOK) 572 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 544 576 := (join (join (join (sound hosts544) (sound hosts548)) (join (sound hosts552) (sound hosts556))) (join (join (sound hosts560) (sound hosts564)) (join (sound hosts568) (sound hosts572))))
end TuranK4Minus.ClassChecks7.B17
