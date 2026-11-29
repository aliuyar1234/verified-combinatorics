import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B82
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2624 : run (hostOK) 2624 4 = true := by decide +kernel
private theorem hosts2628 : run (hostOK) 2628 4 = true := by decide +kernel
private theorem hosts2632 : run (hostOK) 2632 4 = true := by decide +kernel
private theorem hosts2636 : run (hostOK) 2636 4 = true := by decide +kernel
private theorem hosts2640 : run (hostOK) 2640 4 = true := by decide +kernel
private theorem hosts2644 : run (hostOK) 2644 4 = true := by decide +kernel
private theorem hosts2648 : run (hostOK) 2648 4 = true := by decide +kernel
private theorem hosts2652 : run (hostOK) 2652 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2624 2656 := (join (join (join (sound hosts2624) (sound hosts2628)) (join (sound hosts2632) (sound hosts2636))) (join (join (sound hosts2640) (sound hosts2644)) (join (sound hosts2648) (sound hosts2652))))
end TuranK4Minus.ClassChecks7.B82
