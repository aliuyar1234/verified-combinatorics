import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B56
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1792 : run (hostOK) 1792 4 = true := by decide +kernel
private theorem hosts1796 : run (hostOK) 1796 4 = true := by decide +kernel
private theorem hosts1800 : run (hostOK) 1800 4 = true := by decide +kernel
private theorem hosts1804 : run (hostOK) 1804 4 = true := by decide +kernel
private theorem hosts1808 : run (hostOK) 1808 4 = true := by decide +kernel
private theorem hosts1812 : run (hostOK) 1812 4 = true := by decide +kernel
private theorem hosts1816 : run (hostOK) 1816 4 = true := by decide +kernel
private theorem hosts1820 : run (hostOK) 1820 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1792 1824 := (join (join (join (sound hosts1792) (sound hosts1796)) (join (sound hosts1800) (sound hosts1804))) (join (join (sound hosts1808) (sound hosts1812)) (join (sound hosts1816) (sound hosts1820))))
end TuranK4Minus.ClassChecks7.B56
