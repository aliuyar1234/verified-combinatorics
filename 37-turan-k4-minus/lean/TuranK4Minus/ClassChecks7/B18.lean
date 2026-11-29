import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B18
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts576 : run (hostOK) 576 4 = true := by decide +kernel
private theorem hosts580 : run (hostOK) 580 4 = true := by decide +kernel
private theorem hosts584 : run (hostOK) 584 4 = true := by decide +kernel
private theorem hosts588 : run (hostOK) 588 4 = true := by decide +kernel
private theorem hosts592 : run (hostOK) 592 4 = true := by decide +kernel
private theorem hosts596 : run (hostOK) 596 4 = true := by decide +kernel
private theorem hosts600 : run (hostOK) 600 4 = true := by decide +kernel
private theorem hosts604 : run (hostOK) 604 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 576 608 := (join (join (join (sound hosts576) (sound hosts580)) (join (sound hosts584) (sound hosts588))) (join (join (sound hosts592) (sound hosts596)) (join (sound hosts600) (sound hosts604))))
end TuranK4Minus.ClassChecks7.B18
