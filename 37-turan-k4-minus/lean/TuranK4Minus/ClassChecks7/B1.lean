import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B1
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts32 : run (hostOK) 32 4 = true := by decide +kernel
private theorem hosts36 : run (hostOK) 36 4 = true := by decide +kernel
private theorem hosts40 : run (hostOK) 40 4 = true := by decide +kernel
private theorem hosts44 : run (hostOK) 44 4 = true := by decide +kernel
private theorem hosts48 : run (hostOK) 48 4 = true := by decide +kernel
private theorem hosts52 : run (hostOK) 52 4 = true := by decide +kernel
private theorem hosts56 : run (hostOK) 56 4 = true := by decide +kernel
private theorem hosts60 : run (hostOK) 60 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 32 64 := (join (join (join (sound hosts32) (sound hosts36)) (join (sound hosts40) (sound hosts44))) (join (join (sound hosts48) (sound hosts52)) (join (sound hosts56) (sound hosts60))))
end TuranK4Minus.ClassChecks7.B1
