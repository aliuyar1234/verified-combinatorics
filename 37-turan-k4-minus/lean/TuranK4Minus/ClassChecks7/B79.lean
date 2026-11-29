import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B79
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2528 : run (hostOK) 2528 4 = true := by decide +kernel
private theorem hosts2532 : run (hostOK) 2532 4 = true := by decide +kernel
private theorem hosts2536 : run (hostOK) 2536 4 = true := by decide +kernel
private theorem hosts2540 : run (hostOK) 2540 4 = true := by decide +kernel
private theorem hosts2544 : run (hostOK) 2544 4 = true := by decide +kernel
private theorem hosts2548 : run (hostOK) 2548 4 = true := by decide +kernel
private theorem hosts2552 : run (hostOK) 2552 4 = true := by decide +kernel
private theorem hosts2556 : run (hostOK) 2556 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2528 2560 := (join (join (join (sound hosts2528) (sound hosts2532)) (join (sound hosts2536) (sound hosts2540))) (join (join (sound hosts2544) (sound hosts2548)) (join (sound hosts2552) (sound hosts2556))))
end TuranK4Minus.ClassChecks7.B79
