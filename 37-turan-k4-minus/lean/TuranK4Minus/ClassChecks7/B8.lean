import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B8
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts256 : run (hostOK) 256 4 = true := by decide +kernel
private theorem hosts260 : run (hostOK) 260 4 = true := by decide +kernel
private theorem hosts264 : run (hostOK) 264 4 = true := by decide +kernel
private theorem hosts268 : run (hostOK) 268 4 = true := by decide +kernel
private theorem hosts272 : run (hostOK) 272 4 = true := by decide +kernel
private theorem hosts276 : run (hostOK) 276 4 = true := by decide +kernel
private theorem hosts280 : run (hostOK) 280 4 = true := by decide +kernel
private theorem hosts284 : run (hostOK) 284 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 256 288 := (join (join (join (sound hosts256) (sound hosts260)) (join (sound hosts264) (sound hosts268))) (join (join (sound hosts272) (sound hosts276)) (join (sound hosts280) (sound hosts284))))
end TuranK4Minus.ClassChecks7.B8
