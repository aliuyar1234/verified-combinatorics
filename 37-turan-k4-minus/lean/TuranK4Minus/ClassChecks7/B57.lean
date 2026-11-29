import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B57
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1824 : run (hostOK) 1824 4 = true := by decide +kernel
private theorem hosts1828 : run (hostOK) 1828 4 = true := by decide +kernel
private theorem hosts1832 : run (hostOK) 1832 4 = true := by decide +kernel
private theorem hosts1836 : run (hostOK) 1836 4 = true := by decide +kernel
private theorem hosts1840 : run (hostOK) 1840 4 = true := by decide +kernel
private theorem hosts1844 : run (hostOK) 1844 4 = true := by decide +kernel
private theorem hosts1848 : run (hostOK) 1848 4 = true := by decide +kernel
private theorem hosts1852 : run (hostOK) 1852 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1824 1856 := (join (join (join (sound hosts1824) (sound hosts1828)) (join (sound hosts1832) (sound hosts1836))) (join (join (sound hosts1840) (sound hosts1844)) (join (sound hosts1848) (sound hosts1852))))
end TuranK4Minus.ClassChecks7.B57
