import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B51
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1632 : run (hostOK) 1632 4 = true := by decide +kernel
private theorem hosts1636 : run (hostOK) 1636 4 = true := by decide +kernel
private theorem hosts1640 : run (hostOK) 1640 4 = true := by decide +kernel
private theorem hosts1644 : run (hostOK) 1644 4 = true := by decide +kernel
private theorem hosts1648 : run (hostOK) 1648 4 = true := by decide +kernel
private theorem hosts1652 : run (hostOK) 1652 4 = true := by decide +kernel
private theorem hosts1656 : run (hostOK) 1656 4 = true := by decide +kernel
private theorem hosts1660 : run (hostOK) 1660 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1632 1664 := (join (join (join (sound hosts1632) (sound hosts1636)) (join (sound hosts1640) (sound hosts1644))) (join (join (sound hosts1648) (sound hosts1652)) (join (sound hosts1656) (sound hosts1660))))
end TuranK4Minus.ClassChecks7.B51
