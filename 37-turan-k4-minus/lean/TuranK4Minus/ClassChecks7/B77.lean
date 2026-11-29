import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B77
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2464 : run (hostOK) 2464 4 = true := by decide +kernel
private theorem hosts2468 : run (hostOK) 2468 4 = true := by decide +kernel
private theorem hosts2472 : run (hostOK) 2472 4 = true := by decide +kernel
private theorem hosts2476 : run (hostOK) 2476 4 = true := by decide +kernel
private theorem hosts2480 : run (hostOK) 2480 4 = true := by decide +kernel
private theorem hosts2484 : run (hostOK) 2484 4 = true := by decide +kernel
private theorem hosts2488 : run (hostOK) 2488 4 = true := by decide +kernel
private theorem hosts2492 : run (hostOK) 2492 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2464 2496 := (join (join (join (sound hosts2464) (sound hosts2468)) (join (sound hosts2472) (sound hosts2476))) (join (join (sound hosts2480) (sound hosts2484)) (join (sound hosts2488) (sound hosts2492))))
end TuranK4Minus.ClassChecks7.B77
