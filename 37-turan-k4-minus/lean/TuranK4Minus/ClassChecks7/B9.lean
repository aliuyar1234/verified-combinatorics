import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B9
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts288 : run (hostOK) 288 4 = true := by decide +kernel
private theorem hosts292 : run (hostOK) 292 4 = true := by decide +kernel
private theorem hosts296 : run (hostOK) 296 4 = true := by decide +kernel
private theorem hosts300 : run (hostOK) 300 4 = true := by decide +kernel
private theorem hosts304 : run (hostOK) 304 4 = true := by decide +kernel
private theorem hosts308 : run (hostOK) 308 4 = true := by decide +kernel
private theorem hosts312 : run (hostOK) 312 4 = true := by decide +kernel
private theorem hosts316 : run (hostOK) 316 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 288 320 := (join (join (join (sound hosts288) (sound hosts292)) (join (sound hosts296) (sound hosts300))) (join (join (sound hosts304) (sound hosts308)) (join (sound hosts312) (sound hosts316))))
end TuranK4Minus.ClassChecks7.B9
