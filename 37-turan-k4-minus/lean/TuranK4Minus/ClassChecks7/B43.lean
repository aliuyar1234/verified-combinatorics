import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B43
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1376 : run (hostOK) 1376 4 = true := by decide +kernel
private theorem hosts1380 : run (hostOK) 1380 4 = true := by decide +kernel
private theorem hosts1384 : run (hostOK) 1384 4 = true := by decide +kernel
private theorem hosts1388 : run (hostOK) 1388 4 = true := by decide +kernel
private theorem hosts1392 : run (hostOK) 1392 4 = true := by decide +kernel
private theorem hosts1396 : run (hostOK) 1396 4 = true := by decide +kernel
private theorem hosts1400 : run (hostOK) 1400 4 = true := by decide +kernel
private theorem hosts1404 : run (hostOK) 1404 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1376 1408 := (join (join (join (sound hosts1376) (sound hosts1380)) (join (sound hosts1384) (sound hosts1388))) (join (join (sound hosts1392) (sound hosts1396)) (join (sound hosts1400) (sound hosts1404))))
end TuranK4Minus.ClassChecks7.B43
