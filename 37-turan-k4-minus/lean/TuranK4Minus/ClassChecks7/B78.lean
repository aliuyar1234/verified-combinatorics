import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B78
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2496 : run (hostOK) 2496 4 = true := by decide +kernel
private theorem hosts2500 : run (hostOK) 2500 4 = true := by decide +kernel
private theorem hosts2504 : run (hostOK) 2504 4 = true := by decide +kernel
private theorem hosts2508 : run (hostOK) 2508 4 = true := by decide +kernel
private theorem hosts2512 : run (hostOK) 2512 4 = true := by decide +kernel
private theorem hosts2516 : run (hostOK) 2516 4 = true := by decide +kernel
private theorem hosts2520 : run (hostOK) 2520 4 = true := by decide +kernel
private theorem hosts2524 : run (hostOK) 2524 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2496 2528 := (join (join (join (sound hosts2496) (sound hosts2500)) (join (sound hosts2504) (sound hosts2508))) (join (join (sound hosts2512) (sound hosts2516)) (join (sound hosts2520) (sound hosts2524))))
end TuranK4Minus.ClassChecks7.B78
