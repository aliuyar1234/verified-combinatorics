import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B71
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2272 : run (hostOK) 2272 4 = true := by decide +kernel
private theorem hosts2276 : run (hostOK) 2276 4 = true := by decide +kernel
private theorem hosts2280 : run (hostOK) 2280 4 = true := by decide +kernel
private theorem hosts2284 : run (hostOK) 2284 4 = true := by decide +kernel
private theorem hosts2288 : run (hostOK) 2288 4 = true := by decide +kernel
private theorem hosts2292 : run (hostOK) 2292 4 = true := by decide +kernel
private theorem hosts2296 : run (hostOK) 2296 4 = true := by decide +kernel
private theorem hosts2300 : run (hostOK) 2300 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2272 2304 := (join (join (join (sound hosts2272) (sound hosts2276)) (join (sound hosts2280) (sound hosts2284))) (join (join (sound hosts2288) (sound hosts2292)) (join (sound hosts2296) (sound hosts2300))))
end TuranK4Minus.ClassChecks7.B71
