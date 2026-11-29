import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B53
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1696 : run (hostOK) 1696 4 = true := by decide +kernel
private theorem hosts1700 : run (hostOK) 1700 4 = true := by decide +kernel
private theorem hosts1704 : run (hostOK) 1704 4 = true := by decide +kernel
private theorem hosts1708 : run (hostOK) 1708 4 = true := by decide +kernel
private theorem hosts1712 : run (hostOK) 1712 4 = true := by decide +kernel
private theorem hosts1716 : run (hostOK) 1716 4 = true := by decide +kernel
private theorem hosts1720 : run (hostOK) 1720 4 = true := by decide +kernel
private theorem hosts1724 : run (hostOK) 1724 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1696 1728 := (join (join (join (sound hosts1696) (sound hosts1700)) (join (sound hosts1704) (sound hosts1708))) (join (join (sound hosts1712) (sound hosts1716)) (join (sound hosts1720) (sound hosts1724))))
end TuranK4Minus.ClassChecks7.B53
