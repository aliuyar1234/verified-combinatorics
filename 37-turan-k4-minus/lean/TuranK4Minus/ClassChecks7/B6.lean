import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B6
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts192 : run (hostOK) 192 4 = true := by decide +kernel
private theorem hosts196 : run (hostOK) 196 4 = true := by decide +kernel
private theorem hosts200 : run (hostOK) 200 4 = true := by decide +kernel
private theorem hosts204 : run (hostOK) 204 4 = true := by decide +kernel
private theorem hosts208 : run (hostOK) 208 4 = true := by decide +kernel
private theorem hosts212 : run (hostOK) 212 4 = true := by decide +kernel
private theorem hosts216 : run (hostOK) 216 4 = true := by decide +kernel
private theorem hosts220 : run (hostOK) 220 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 192 224 := (join (join (join (sound hosts192) (sound hosts196)) (join (sound hosts200) (sound hosts204))) (join (join (sound hosts208) (sound hosts212)) (join (sound hosts216) (sound hosts220))))
end TuranK4Minus.ClassChecks7.B6
