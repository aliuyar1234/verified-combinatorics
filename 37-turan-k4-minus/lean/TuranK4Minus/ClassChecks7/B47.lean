import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B47
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1504 : run (hostOK) 1504 4 = true := by decide +kernel
private theorem hosts1508 : run (hostOK) 1508 4 = true := by decide +kernel
private theorem hosts1512 : run (hostOK) 1512 4 = true := by decide +kernel
private theorem hosts1516 : run (hostOK) 1516 4 = true := by decide +kernel
private theorem hosts1520 : run (hostOK) 1520 4 = true := by decide +kernel
private theorem hosts1524 : run (hostOK) 1524 4 = true := by decide +kernel
private theorem hosts1528 : run (hostOK) 1528 4 = true := by decide +kernel
private theorem hosts1532 : run (hostOK) 1532 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1504 1536 := (join (join (join (sound hosts1504) (sound hosts1508)) (join (sound hosts1512) (sound hosts1516))) (join (join (sound hosts1520) (sound hosts1524)) (join (sound hosts1528) (sound hosts1532))))
end TuranK4Minus.ClassChecks7.B47
