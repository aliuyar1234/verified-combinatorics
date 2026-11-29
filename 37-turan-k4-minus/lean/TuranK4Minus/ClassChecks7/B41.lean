import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B41
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1312 : run (hostOK) 1312 4 = true := by decide +kernel
private theorem hosts1316 : run (hostOK) 1316 4 = true := by decide +kernel
private theorem hosts1320 : run (hostOK) 1320 4 = true := by decide +kernel
private theorem hosts1324 : run (hostOK) 1324 4 = true := by decide +kernel
private theorem hosts1328 : run (hostOK) 1328 4 = true := by decide +kernel
private theorem hosts1332 : run (hostOK) 1332 4 = true := by decide +kernel
private theorem hosts1336 : run (hostOK) 1336 4 = true := by decide +kernel
private theorem hosts1340 : run (hostOK) 1340 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1312 1344 := (join (join (join (sound hosts1312) (sound hosts1316)) (join (sound hosts1320) (sound hosts1324))) (join (join (sound hosts1328) (sound hosts1332)) (join (sound hosts1336) (sound hosts1340))))
end TuranK4Minus.ClassChecks7.B41
