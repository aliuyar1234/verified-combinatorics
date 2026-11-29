import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B50
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1600 : run (hostOK) 1600 4 = true := by decide +kernel
private theorem hosts1604 : run (hostOK) 1604 4 = true := by decide +kernel
private theorem hosts1608 : run (hostOK) 1608 4 = true := by decide +kernel
private theorem hosts1612 : run (hostOK) 1612 4 = true := by decide +kernel
private theorem hosts1616 : run (hostOK) 1616 4 = true := by decide +kernel
private theorem hosts1620 : run (hostOK) 1620 4 = true := by decide +kernel
private theorem hosts1624 : run (hostOK) 1624 4 = true := by decide +kernel
private theorem hosts1628 : run (hostOK) 1628 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1600 1632 := (join (join (join (sound hosts1600) (sound hosts1604)) (join (sound hosts1608) (sound hosts1612))) (join (join (sound hosts1616) (sound hosts1620)) (join (sound hosts1624) (sound hosts1628))))
end TuranK4Minus.ClassChecks7.B50
