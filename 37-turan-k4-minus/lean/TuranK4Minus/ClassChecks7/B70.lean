import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B70
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2240 : run (hostOK) 2240 4 = true := by decide +kernel
private theorem hosts2244 : run (hostOK) 2244 4 = true := by decide +kernel
private theorem hosts2248 : run (hostOK) 2248 4 = true := by decide +kernel
private theorem hosts2252 : run (hostOK) 2252 4 = true := by decide +kernel
private theorem hosts2256 : run (hostOK) 2256 4 = true := by decide +kernel
private theorem hosts2260 : run (hostOK) 2260 4 = true := by decide +kernel
private theorem hosts2264 : run (hostOK) 2264 4 = true := by decide +kernel
private theorem hosts2268 : run (hostOK) 2268 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2240 2272 := (join (join (join (sound hosts2240) (sound hosts2244)) (join (sound hosts2248) (sound hosts2252))) (join (join (sound hosts2256) (sound hosts2260)) (join (sound hosts2264) (sound hosts2268))))
end TuranK4Minus.ClassChecks7.B70
