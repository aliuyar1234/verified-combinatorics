import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B2
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts64 : run (hostOK) 64 4 = true := by decide +kernel
private theorem hosts68 : run (hostOK) 68 4 = true := by decide +kernel
private theorem hosts72 : run (hostOK) 72 4 = true := by decide +kernel
private theorem hosts76 : run (hostOK) 76 4 = true := by decide +kernel
private theorem hosts80 : run (hostOK) 80 4 = true := by decide +kernel
private theorem hosts84 : run (hostOK) 84 4 = true := by decide +kernel
private theorem hosts88 : run (hostOK) 88 4 = true := by decide +kernel
private theorem hosts92 : run (hostOK) 92 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 64 96 := (join (join (join (sound hosts64) (sound hosts68)) (join (sound hosts72) (sound hosts76))) (join (join (sound hosts80) (sound hosts84)) (join (sound hosts88) (sound hosts92))))
end TuranK4Minus.ClassChecks7.B2
