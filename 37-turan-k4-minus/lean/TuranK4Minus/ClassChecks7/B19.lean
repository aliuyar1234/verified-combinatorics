import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B19
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts608 : run (hostOK) 608 4 = true := by decide +kernel
private theorem hosts612 : run (hostOK) 612 4 = true := by decide +kernel
private theorem hosts616 : run (hostOK) 616 4 = true := by decide +kernel
private theorem hosts620 : run (hostOK) 620 4 = true := by decide +kernel
private theorem hosts624 : run (hostOK) 624 4 = true := by decide +kernel
private theorem hosts628 : run (hostOK) 628 4 = true := by decide +kernel
private theorem hosts632 : run (hostOK) 632 4 = true := by decide +kernel
private theorem hosts636 : run (hostOK) 636 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 608 640 := (join (join (join (sound hosts608) (sound hosts612)) (join (sound hosts616) (sound hosts620))) (join (join (sound hosts624) (sound hosts628)) (join (sound hosts632) (sound hosts636))))
end TuranK4Minus.ClassChecks7.B19
