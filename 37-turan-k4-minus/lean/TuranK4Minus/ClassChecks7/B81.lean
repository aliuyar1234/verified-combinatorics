import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B81
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2592 : run (hostOK) 2592 4 = true := by decide +kernel
private theorem hosts2596 : run (hostOK) 2596 4 = true := by decide +kernel
private theorem hosts2600 : run (hostOK) 2600 4 = true := by decide +kernel
private theorem hosts2604 : run (hostOK) 2604 4 = true := by decide +kernel
private theorem hosts2608 : run (hostOK) 2608 4 = true := by decide +kernel
private theorem hosts2612 : run (hostOK) 2612 4 = true := by decide +kernel
private theorem hosts2616 : run (hostOK) 2616 4 = true := by decide +kernel
private theorem hosts2620 : run (hostOK) 2620 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2592 2624 := (join (join (join (sound hosts2592) (sound hosts2596)) (join (sound hosts2600) (sound hosts2604))) (join (join (sound hosts2608) (sound hosts2612)) (join (sound hosts2616) (sound hosts2620))))
end TuranK4Minus.ClassChecks7.B81
