import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B49
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1568 : run (hostOK) 1568 4 = true := by decide +kernel
private theorem hosts1572 : run (hostOK) 1572 4 = true := by decide +kernel
private theorem hosts1576 : run (hostOK) 1576 4 = true := by decide +kernel
private theorem hosts1580 : run (hostOK) 1580 4 = true := by decide +kernel
private theorem hosts1584 : run (hostOK) 1584 4 = true := by decide +kernel
private theorem hosts1588 : run (hostOK) 1588 4 = true := by decide +kernel
private theorem hosts1592 : run (hostOK) 1592 4 = true := by decide +kernel
private theorem hosts1596 : run (hostOK) 1596 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1568 1600 := (join (join (join (sound hosts1568) (sound hosts1572)) (join (sound hosts1576) (sound hosts1580))) (join (join (sound hosts1584) (sound hosts1588)) (join (sound hosts1592) (sound hosts1596))))
end TuranK4Minus.ClassChecks7.B49
