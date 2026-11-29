import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B83
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2656 : run (hostOK) 2656 4 = true := by decide +kernel
private theorem hosts2660 : run (hostOK) 2660 4 = true := by decide +kernel
private theorem hosts2664 : run (hostOK) 2664 4 = true := by decide +kernel
private theorem hosts2668 : run (hostOK) 2668 4 = true := by decide +kernel
private theorem hosts2672 : run (hostOK) 2672 4 = true := by decide +kernel
private theorem hosts2676 : run (hostOK) 2676 4 = true := by decide +kernel
private theorem hosts2680 : run (hostOK) 2680 4 = true := by decide +kernel
private theorem hosts2684 : run (hostOK) 2684 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2656 2688 := (join (join (join (sound hosts2656) (sound hosts2660)) (join (sound hosts2664) (sound hosts2668))) (join (join (sound hosts2672) (sound hosts2676)) (join (sound hosts2680) (sound hosts2684))))
end TuranK4Minus.ClassChecks7.B83
