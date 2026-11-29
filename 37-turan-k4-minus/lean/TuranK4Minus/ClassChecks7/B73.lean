import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B73
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2336 : run (hostOK) 2336 4 = true := by decide +kernel
private theorem hosts2340 : run (hostOK) 2340 4 = true := by decide +kernel
private theorem hosts2344 : run (hostOK) 2344 4 = true := by decide +kernel
private theorem hosts2348 : run (hostOK) 2348 4 = true := by decide +kernel
private theorem hosts2352 : run (hostOK) 2352 4 = true := by decide +kernel
private theorem hosts2356 : run (hostOK) 2356 4 = true := by decide +kernel
private theorem hosts2360 : run (hostOK) 2360 4 = true := by decide +kernel
private theorem hosts2364 : run (hostOK) 2364 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2336 2368 := (join (join (join (sound hosts2336) (sound hosts2340)) (join (sound hosts2344) (sound hosts2348))) (join (join (sound hosts2352) (sound hosts2356)) (join (sound hosts2360) (sound hosts2364))))
end TuranK4Minus.ClassChecks7.B73
