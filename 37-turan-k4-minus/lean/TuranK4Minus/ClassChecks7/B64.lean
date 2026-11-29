import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B64
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2048 : run (hostOK) 2048 4 = true := by decide +kernel
private theorem hosts2052 : run (hostOK) 2052 4 = true := by decide +kernel
private theorem hosts2056 : run (hostOK) 2056 4 = true := by decide +kernel
private theorem hosts2060 : run (hostOK) 2060 4 = true := by decide +kernel
private theorem hosts2064 : run (hostOK) 2064 4 = true := by decide +kernel
private theorem hosts2068 : run (hostOK) 2068 4 = true := by decide +kernel
private theorem hosts2072 : run (hostOK) 2072 4 = true := by decide +kernel
private theorem hosts2076 : run (hostOK) 2076 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2048 2080 := (join (join (join (sound hosts2048) (sound hosts2052)) (join (sound hosts2056) (sound hosts2060))) (join (join (sound hosts2064) (sound hosts2068)) (join (sound hosts2072) (sound hosts2076))))
end TuranK4Minus.ClassChecks7.B64
