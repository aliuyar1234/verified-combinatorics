import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B80
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2560 : run (hostOK) 2560 4 = true := by decide +kernel
private theorem hosts2564 : run (hostOK) 2564 4 = true := by decide +kernel
private theorem hosts2568 : run (hostOK) 2568 4 = true := by decide +kernel
private theorem hosts2572 : run (hostOK) 2572 4 = true := by decide +kernel
private theorem hosts2576 : run (hostOK) 2576 4 = true := by decide +kernel
private theorem hosts2580 : run (hostOK) 2580 4 = true := by decide +kernel
private theorem hosts2584 : run (hostOK) 2584 4 = true := by decide +kernel
private theorem hosts2588 : run (hostOK) 2588 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2560 2592 := (join (join (join (sound hosts2560) (sound hosts2564)) (join (sound hosts2568) (sound hosts2572))) (join (join (sound hosts2576) (sound hosts2580)) (join (sound hosts2584) (sound hosts2588))))
end TuranK4Minus.ClassChecks7.B80
