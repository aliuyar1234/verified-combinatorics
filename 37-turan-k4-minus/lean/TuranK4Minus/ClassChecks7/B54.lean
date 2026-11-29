import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B54
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1728 : run (hostOK) 1728 4 = true := by decide +kernel
private theorem hosts1732 : run (hostOK) 1732 4 = true := by decide +kernel
private theorem hosts1736 : run (hostOK) 1736 4 = true := by decide +kernel
private theorem hosts1740 : run (hostOK) 1740 4 = true := by decide +kernel
private theorem hosts1744 : run (hostOK) 1744 4 = true := by decide +kernel
private theorem hosts1748 : run (hostOK) 1748 4 = true := by decide +kernel
private theorem hosts1752 : run (hostOK) 1752 4 = true := by decide +kernel
private theorem hosts1756 : run (hostOK) 1756 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1728 1760 := (join (join (join (sound hosts1728) (sound hosts1732)) (join (sound hosts1736) (sound hosts1740))) (join (join (sound hosts1744) (sound hosts1748)) (join (sound hosts1752) (sound hosts1756))))
end TuranK4Minus.ClassChecks7.B54
