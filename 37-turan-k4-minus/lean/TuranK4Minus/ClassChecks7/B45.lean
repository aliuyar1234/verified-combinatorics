import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B45
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1440 : run (hostOK) 1440 4 = true := by decide +kernel
private theorem hosts1444 : run (hostOK) 1444 4 = true := by decide +kernel
private theorem hosts1448 : run (hostOK) 1448 4 = true := by decide +kernel
private theorem hosts1452 : run (hostOK) 1452 4 = true := by decide +kernel
private theorem hosts1456 : run (hostOK) 1456 4 = true := by decide +kernel
private theorem hosts1460 : run (hostOK) 1460 4 = true := by decide +kernel
private theorem hosts1464 : run (hostOK) 1464 4 = true := by decide +kernel
private theorem hosts1468 : run (hostOK) 1468 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1440 1472 := (join (join (join (sound hosts1440) (sound hosts1444)) (join (sound hosts1448) (sound hosts1452))) (join (join (sound hosts1456) (sound hosts1460)) (join (sound hosts1464) (sound hosts1468))))
end TuranK4Minus.ClassChecks7.B45
