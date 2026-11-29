import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B14
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts448 : run (hostOK) 448 4 = true := by decide +kernel
private theorem hosts452 : run (hostOK) 452 4 = true := by decide +kernel
private theorem hosts456 : run (hostOK) 456 4 = true := by decide +kernel
private theorem hosts460 : run (hostOK) 460 4 = true := by decide +kernel
private theorem hosts464 : run (hostOK) 464 4 = true := by decide +kernel
private theorem hosts468 : run (hostOK) 468 4 = true := by decide +kernel
private theorem hosts472 : run (hostOK) 472 4 = true := by decide +kernel
private theorem hosts476 : run (hostOK) 476 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 448 480 := (join (join (join (sound hosts448) (sound hosts452)) (join (sound hosts456) (sound hosts460))) (join (join (sound hosts464) (sound hosts468)) (join (sound hosts472) (sound hosts476))))
end TuranK4Minus.ClassChecks7.B14
