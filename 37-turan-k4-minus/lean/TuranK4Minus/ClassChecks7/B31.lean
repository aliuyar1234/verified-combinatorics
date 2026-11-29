import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B31
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts992 : run (hostOK) 992 4 = true := by decide +kernel
private theorem hosts996 : run (hostOK) 996 4 = true := by decide +kernel
private theorem hosts1000 : run (hostOK) 1000 4 = true := by decide +kernel
private theorem hosts1004 : run (hostOK) 1004 4 = true := by decide +kernel
private theorem hosts1008 : run (hostOK) 1008 4 = true := by decide +kernel
private theorem hosts1012 : run (hostOK) 1012 4 = true := by decide +kernel
private theorem hosts1016 : run (hostOK) 1016 4 = true := by decide +kernel
private theorem hosts1020 : run (hostOK) 1020 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 992 1024 := (join (join (join (sound hosts992) (sound hosts996)) (join (sound hosts1000) (sound hosts1004))) (join (join (sound hosts1008) (sound hosts1012)) (join (sound hosts1016) (sound hosts1020))))
end TuranK4Minus.ClassChecks7.B31
