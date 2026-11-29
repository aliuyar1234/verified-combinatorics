import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B42
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1344 : run (hostOK) 1344 4 = true := by decide +kernel
private theorem hosts1348 : run (hostOK) 1348 4 = true := by decide +kernel
private theorem hosts1352 : run (hostOK) 1352 4 = true := by decide +kernel
private theorem hosts1356 : run (hostOK) 1356 4 = true := by decide +kernel
private theorem hosts1360 : run (hostOK) 1360 4 = true := by decide +kernel
private theorem hosts1364 : run (hostOK) 1364 4 = true := by decide +kernel
private theorem hosts1368 : run (hostOK) 1368 4 = true := by decide +kernel
private theorem hosts1372 : run (hostOK) 1372 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1344 1376 := (join (join (join (sound hosts1344) (sound hosts1348)) (join (sound hosts1352) (sound hosts1356))) (join (join (sound hosts1360) (sound hosts1364)) (join (sound hosts1368) (sound hosts1372))))
end TuranK4Minus.ClassChecks7.B42
