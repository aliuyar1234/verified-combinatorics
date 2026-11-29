import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B48
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1536 : run (hostOK) 1536 4 = true := by decide +kernel
private theorem hosts1540 : run (hostOK) 1540 4 = true := by decide +kernel
private theorem hosts1544 : run (hostOK) 1544 4 = true := by decide +kernel
private theorem hosts1548 : run (hostOK) 1548 4 = true := by decide +kernel
private theorem hosts1552 : run (hostOK) 1552 4 = true := by decide +kernel
private theorem hosts1556 : run (hostOK) 1556 4 = true := by decide +kernel
private theorem hosts1560 : run (hostOK) 1560 4 = true := by decide +kernel
private theorem hosts1564 : run (hostOK) 1564 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1536 1568 := (join (join (join (sound hosts1536) (sound hosts1540)) (join (sound hosts1544) (sound hosts1548))) (join (join (sound hosts1552) (sound hosts1556)) (join (sound hosts1560) (sound hosts1564))))
end TuranK4Minus.ClassChecks7.B48
