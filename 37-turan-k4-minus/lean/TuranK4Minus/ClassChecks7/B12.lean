import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B12
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts384 : run (hostOK) 384 4 = true := by decide +kernel
private theorem hosts388 : run (hostOK) 388 4 = true := by decide +kernel
private theorem hosts392 : run (hostOK) 392 4 = true := by decide +kernel
private theorem hosts396 : run (hostOK) 396 4 = true := by decide +kernel
private theorem hosts400 : run (hostOK) 400 4 = true := by decide +kernel
private theorem hosts404 : run (hostOK) 404 4 = true := by decide +kernel
private theorem hosts408 : run (hostOK) 408 4 = true := by decide +kernel
private theorem hosts412 : run (hostOK) 412 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 384 416 := (join (join (join (sound hosts384) (sound hosts388)) (join (sound hosts392) (sound hosts396))) (join (join (sound hosts400) (sound hosts404)) (join (sound hosts408) (sound hosts412))))
end TuranK4Minus.ClassChecks7.B12
