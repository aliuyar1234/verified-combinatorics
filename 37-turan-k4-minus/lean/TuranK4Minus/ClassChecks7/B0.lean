import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B0
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts0 : run (hostOK) 0 4 = true := by decide +kernel
private theorem hosts4 : run (hostOK) 4 4 = true := by decide +kernel
private theorem hosts8 : run (hostOK) 8 4 = true := by decide +kernel
private theorem hosts12 : run (hostOK) 12 4 = true := by decide +kernel
private theorem hosts16 : run (hostOK) 16 4 = true := by decide +kernel
private theorem hosts20 : run (hostOK) 20 4 = true := by decide +kernel
private theorem hosts24 : run (hostOK) 24 4 = true := by decide +kernel
private theorem hosts28 : run (hostOK) 28 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 0 32 := (join (join (join (sound hosts0) (sound hosts4)) (join (sound hosts8) (sound hosts12))) (join (join (sound hosts16) (sound hosts20)) (join (sound hosts24) (sound hosts28))))
end TuranK4Minus.ClassChecks7.B0
