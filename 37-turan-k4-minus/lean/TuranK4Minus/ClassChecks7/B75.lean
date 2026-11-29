import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B75
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2400 : run (hostOK) 2400 4 = true := by decide +kernel
private theorem hosts2404 : run (hostOK) 2404 4 = true := by decide +kernel
private theorem hosts2408 : run (hostOK) 2408 4 = true := by decide +kernel
private theorem hosts2412 : run (hostOK) 2412 4 = true := by decide +kernel
private theorem hosts2416 : run (hostOK) 2416 4 = true := by decide +kernel
private theorem hosts2420 : run (hostOK) 2420 4 = true := by decide +kernel
private theorem hosts2424 : run (hostOK) 2424 4 = true := by decide +kernel
private theorem hosts2428 : run (hostOK) 2428 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2400 2432 := (join (join (join (sound hosts2400) (sound hosts2404)) (join (sound hosts2408) (sound hosts2412))) (join (join (sound hosts2416) (sound hosts2420)) (join (sound hosts2424) (sound hosts2428))))
end TuranK4Minus.ClassChecks7.B75
