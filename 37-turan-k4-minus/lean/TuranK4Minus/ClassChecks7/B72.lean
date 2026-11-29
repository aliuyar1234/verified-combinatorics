import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B72
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2304 : run (hostOK) 2304 4 = true := by decide +kernel
private theorem hosts2308 : run (hostOK) 2308 4 = true := by decide +kernel
private theorem hosts2312 : run (hostOK) 2312 4 = true := by decide +kernel
private theorem hosts2316 : run (hostOK) 2316 4 = true := by decide +kernel
private theorem hosts2320 : run (hostOK) 2320 4 = true := by decide +kernel
private theorem hosts2324 : run (hostOK) 2324 4 = true := by decide +kernel
private theorem hosts2328 : run (hostOK) 2328 4 = true := by decide +kernel
private theorem hosts2332 : run (hostOK) 2332 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2304 2336 := (join (join (join (sound hosts2304) (sound hosts2308)) (join (sound hosts2312) (sound hosts2316))) (join (join (sound hosts2320) (sound hosts2324)) (join (sound hosts2328) (sound hosts2332))))
end TuranK4Minus.ClassChecks7.B72
