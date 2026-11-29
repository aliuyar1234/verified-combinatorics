import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B15
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts480 : run (hostOK) 480 4 = true := by decide +kernel
private theorem hosts484 : run (hostOK) 484 4 = true := by decide +kernel
private theorem hosts488 : run (hostOK) 488 4 = true := by decide +kernel
private theorem hosts492 : run (hostOK) 492 4 = true := by decide +kernel
private theorem hosts496 : run (hostOK) 496 4 = true := by decide +kernel
private theorem hosts500 : run (hostOK) 500 4 = true := by decide +kernel
private theorem hosts504 : run (hostOK) 504 4 = true := by decide +kernel
private theorem hosts508 : run (hostOK) 508 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 480 512 := (join (join (join (sound hosts480) (sound hosts484)) (join (sound hosts488) (sound hosts492))) (join (join (sound hosts496) (sound hosts500)) (join (sound hosts504) (sound hosts508))))
end TuranK4Minus.ClassChecks7.B15
