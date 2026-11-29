import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B44
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1408 : run (hostOK) 1408 4 = true := by decide +kernel
private theorem hosts1412 : run (hostOK) 1412 4 = true := by decide +kernel
private theorem hosts1416 : run (hostOK) 1416 4 = true := by decide +kernel
private theorem hosts1420 : run (hostOK) 1420 4 = true := by decide +kernel
private theorem hosts1424 : run (hostOK) 1424 4 = true := by decide +kernel
private theorem hosts1428 : run (hostOK) 1428 4 = true := by decide +kernel
private theorem hosts1432 : run (hostOK) 1432 4 = true := by decide +kernel
private theorem hosts1436 : run (hostOK) 1436 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1408 1440 := (join (join (join (sound hosts1408) (sound hosts1412)) (join (sound hosts1416) (sound hosts1420))) (join (join (sound hosts1424) (sound hosts1428)) (join (sound hosts1432) (sound hosts1436))))
end TuranK4Minus.ClassChecks7.B44
