import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B46
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1472 : run (hostOK) 1472 4 = true := by decide +kernel
private theorem hosts1476 : run (hostOK) 1476 4 = true := by decide +kernel
private theorem hosts1480 : run (hostOK) 1480 4 = true := by decide +kernel
private theorem hosts1484 : run (hostOK) 1484 4 = true := by decide +kernel
private theorem hosts1488 : run (hostOK) 1488 4 = true := by decide +kernel
private theorem hosts1492 : run (hostOK) 1492 4 = true := by decide +kernel
private theorem hosts1496 : run (hostOK) 1496 4 = true := by decide +kernel
private theorem hosts1500 : run (hostOK) 1500 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1472 1504 := (join (join (join (sound hosts1472) (sound hosts1476)) (join (sound hosts1480) (sound hosts1484))) (join (join (sound hosts1488) (sound hosts1492)) (join (sound hosts1496) (sound hosts1500))))
end TuranK4Minus.ClassChecks7.B46
