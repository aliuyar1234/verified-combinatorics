import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B16
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts512 : run (hostOK) 512 4 = true := by decide +kernel
private theorem hosts516 : run (hostOK) 516 4 = true := by decide +kernel
private theorem hosts520 : run (hostOK) 520 4 = true := by decide +kernel
private theorem hosts524 : run (hostOK) 524 4 = true := by decide +kernel
private theorem hosts528 : run (hostOK) 528 4 = true := by decide +kernel
private theorem hosts532 : run (hostOK) 532 4 = true := by decide +kernel
private theorem hosts536 : run (hostOK) 536 4 = true := by decide +kernel
private theorem hosts540 : run (hostOK) 540 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 512 544 := (join (join (join (sound hosts512) (sound hosts516)) (join (sound hosts520) (sound hosts524))) (join (join (sound hosts528) (sound hosts532)) (join (sound hosts536) (sound hosts540))))
end TuranK4Minus.ClassChecks7.B16
