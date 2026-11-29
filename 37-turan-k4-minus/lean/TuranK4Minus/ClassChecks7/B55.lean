import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B55
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1760 : run (hostOK) 1760 4 = true := by decide +kernel
private theorem hosts1764 : run (hostOK) 1764 4 = true := by decide +kernel
private theorem hosts1768 : run (hostOK) 1768 4 = true := by decide +kernel
private theorem hosts1772 : run (hostOK) 1772 4 = true := by decide +kernel
private theorem hosts1776 : run (hostOK) 1776 4 = true := by decide +kernel
private theorem hosts1780 : run (hostOK) 1780 4 = true := by decide +kernel
private theorem hosts1784 : run (hostOK) 1784 4 = true := by decide +kernel
private theorem hosts1788 : run (hostOK) 1788 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1760 1792 := (join (join (join (sound hosts1760) (sound hosts1764)) (join (sound hosts1768) (sound hosts1772))) (join (join (sound hosts1776) (sound hosts1780)) (join (sound hosts1784) (sound hosts1788))))
end TuranK4Minus.ClassChecks7.B55
