import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B10
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts320 : run (hostOK) 320 4 = true := by decide +kernel
private theorem hosts324 : run (hostOK) 324 4 = true := by decide +kernel
private theorem hosts328 : run (hostOK) 328 4 = true := by decide +kernel
private theorem hosts332 : run (hostOK) 332 4 = true := by decide +kernel
private theorem hosts336 : run (hostOK) 336 4 = true := by decide +kernel
private theorem hosts340 : run (hostOK) 340 4 = true := by decide +kernel
private theorem hosts344 : run (hostOK) 344 4 = true := by decide +kernel
private theorem hosts348 : run (hostOK) 348 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 320 352 := (join (join (join (sound hosts320) (sound hosts324)) (join (sound hosts328) (sound hosts332))) (join (join (sound hosts336) (sound hosts340)) (join (sound hosts344) (sound hosts348))))
end TuranK4Minus.ClassChecks7.B10
