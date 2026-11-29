import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B3
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts96 : run (hostOK) 96 4 = true := by decide +kernel
private theorem hosts100 : run (hostOK) 100 4 = true := by decide +kernel
private theorem hosts104 : run (hostOK) 104 4 = true := by decide +kernel
private theorem hosts108 : run (hostOK) 108 4 = true := by decide +kernel
private theorem hosts112 : run (hostOK) 112 4 = true := by decide +kernel
private theorem hosts116 : run (hostOK) 116 4 = true := by decide +kernel
private theorem hosts120 : run (hostOK) 120 4 = true := by decide +kernel
private theorem hosts124 : run (hostOK) 124 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 96 128 := (join (join (join (sound hosts96) (sound hosts100)) (join (sound hosts104) (sound hosts108))) (join (join (sound hosts112) (sound hosts116)) (join (sound hosts120) (sound hosts124))))
end TuranK4Minus.ClassChecks7.B3
