import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B25
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts800 : run (hostOK) 800 4 = true := by decide +kernel
private theorem hosts804 : run (hostOK) 804 4 = true := by decide +kernel
private theorem hosts808 : run (hostOK) 808 4 = true := by decide +kernel
private theorem hosts812 : run (hostOK) 812 4 = true := by decide +kernel
private theorem hosts816 : run (hostOK) 816 4 = true := by decide +kernel
private theorem hosts820 : run (hostOK) 820 4 = true := by decide +kernel
private theorem hosts824 : run (hostOK) 824 4 = true := by decide +kernel
private theorem hosts828 : run (hostOK) 828 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 800 832 := (join (join (join (sound hosts800) (sound hosts804)) (join (sound hosts808) (sound hosts812))) (join (join (sound hosts816) (sound hosts820)) (join (sound hosts824) (sound hosts828))))
end TuranK4Minus.ClassChecks7.B25
