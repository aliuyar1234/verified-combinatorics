import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B7
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts224 : run (hostOK) 224 4 = true := by decide +kernel
private theorem hosts228 : run (hostOK) 228 4 = true := by decide +kernel
private theorem hosts232 : run (hostOK) 232 4 = true := by decide +kernel
private theorem hosts236 : run (hostOK) 236 4 = true := by decide +kernel
private theorem hosts240 : run (hostOK) 240 4 = true := by decide +kernel
private theorem hosts244 : run (hostOK) 244 4 = true := by decide +kernel
private theorem hosts248 : run (hostOK) 248 4 = true := by decide +kernel
private theorem hosts252 : run (hostOK) 252 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 224 256 := (join (join (join (sound hosts224) (sound hosts228)) (join (sound hosts232) (sound hosts236))) (join (join (sound hosts240) (sound hosts244)) (join (sound hosts248) (sound hosts252))))
end TuranK4Minus.ClassChecks7.B7
