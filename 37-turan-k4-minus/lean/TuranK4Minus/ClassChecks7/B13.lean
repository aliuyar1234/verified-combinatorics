import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B13
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts416 : run (hostOK) 416 4 = true := by decide +kernel
private theorem hosts420 : run (hostOK) 420 4 = true := by decide +kernel
private theorem hosts424 : run (hostOK) 424 4 = true := by decide +kernel
private theorem hosts428 : run (hostOK) 428 4 = true := by decide +kernel
private theorem hosts432 : run (hostOK) 432 4 = true := by decide +kernel
private theorem hosts436 : run (hostOK) 436 4 = true := by decide +kernel
private theorem hosts440 : run (hostOK) 440 4 = true := by decide +kernel
private theorem hosts444 : run (hostOK) 444 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 416 448 := (join (join (join (sound hosts416) (sound hosts420)) (join (sound hosts424) (sound hosts428))) (join (join (sound hosts432) (sound hosts436)) (join (sound hosts440) (sound hosts444))))
end TuranK4Minus.ClassChecks7.B13
