import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B74
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2368 : run (hostOK) 2368 4 = true := by decide +kernel
private theorem hosts2372 : run (hostOK) 2372 4 = true := by decide +kernel
private theorem hosts2376 : run (hostOK) 2376 4 = true := by decide +kernel
private theorem hosts2380 : run (hostOK) 2380 4 = true := by decide +kernel
private theorem hosts2384 : run (hostOK) 2384 4 = true := by decide +kernel
private theorem hosts2388 : run (hostOK) 2388 4 = true := by decide +kernel
private theorem hosts2392 : run (hostOK) 2392 4 = true := by decide +kernel
private theorem hosts2396 : run (hostOK) 2396 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2368 2400 := (join (join (join (sound hosts2368) (sound hosts2372)) (join (sound hosts2376) (sound hosts2380))) (join (join (sound hosts2384) (sound hosts2388)) (join (sound hosts2392) (sound hosts2396))))
end TuranK4Minus.ClassChecks7.B74
