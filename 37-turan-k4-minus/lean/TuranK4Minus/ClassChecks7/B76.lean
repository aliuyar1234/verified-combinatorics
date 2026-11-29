import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B76
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2432 : run (hostOK) 2432 4 = true := by decide +kernel
private theorem hosts2436 : run (hostOK) 2436 4 = true := by decide +kernel
private theorem hosts2440 : run (hostOK) 2440 4 = true := by decide +kernel
private theorem hosts2444 : run (hostOK) 2444 4 = true := by decide +kernel
private theorem hosts2448 : run (hostOK) 2448 4 = true := by decide +kernel
private theorem hosts2452 : run (hostOK) 2452 4 = true := by decide +kernel
private theorem hosts2456 : run (hostOK) 2456 4 = true := by decide +kernel
private theorem hosts2460 : run (hostOK) 2460 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2432 2464 := (join (join (join (sound hosts2432) (sound hosts2436)) (join (sound hosts2440) (sound hosts2444))) (join (join (sound hosts2448) (sound hosts2452)) (join (sound hosts2456) (sound hosts2460))))
end TuranK4Minus.ClassChecks7.B76
