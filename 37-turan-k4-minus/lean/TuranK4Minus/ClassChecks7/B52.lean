import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B52
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1664 : run (hostOK) 1664 4 = true := by decide +kernel
private theorem hosts1668 : run (hostOK) 1668 4 = true := by decide +kernel
private theorem hosts1672 : run (hostOK) 1672 4 = true := by decide +kernel
private theorem hosts1676 : run (hostOK) 1676 4 = true := by decide +kernel
private theorem hosts1680 : run (hostOK) 1680 4 = true := by decide +kernel
private theorem hosts1684 : run (hostOK) 1684 4 = true := by decide +kernel
private theorem hosts1688 : run (hostOK) 1688 4 = true := by decide +kernel
private theorem hosts1692 : run (hostOK) 1692 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1664 1696 := (join (join (join (sound hosts1664) (sound hosts1668)) (join (sound hosts1672) (sound hosts1676))) (join (join (sound hosts1680) (sound hosts1684)) (join (sound hosts1688) (sound hosts1692))))
end TuranK4Minus.ClassChecks7.B52
