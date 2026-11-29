import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B40
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1280 : run (hostOK) 1280 4 = true := by decide +kernel
private theorem hosts1284 : run (hostOK) 1284 4 = true := by decide +kernel
private theorem hosts1288 : run (hostOK) 1288 4 = true := by decide +kernel
private theorem hosts1292 : run (hostOK) 1292 4 = true := by decide +kernel
private theorem hosts1296 : run (hostOK) 1296 4 = true := by decide +kernel
private theorem hosts1300 : run (hostOK) 1300 4 = true := by decide +kernel
private theorem hosts1304 : run (hostOK) 1304 4 = true := by decide +kernel
private theorem hosts1308 : run (hostOK) 1308 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1280 1312 := (join (join (join (sound hosts1280) (sound hosts1284)) (join (sound hosts1288) (sound hosts1292))) (join (join (sound hosts1296) (sound hosts1300)) (join (sound hosts1304) (sound hosts1308))))
end TuranK4Minus.ClassChecks7.B40
