import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B38
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1216 : run (hostOK) 1216 4 = true := by decide +kernel
private theorem hosts1220 : run (hostOK) 1220 4 = true := by decide +kernel
private theorem hosts1224 : run (hostOK) 1224 4 = true := by decide +kernel
private theorem hosts1228 : run (hostOK) 1228 4 = true := by decide +kernel
private theorem hosts1232 : run (hostOK) 1232 4 = true := by decide +kernel
private theorem hosts1236 : run (hostOK) 1236 4 = true := by decide +kernel
private theorem hosts1240 : run (hostOK) 1240 4 = true := by decide +kernel
private theorem hosts1244 : run (hostOK) 1244 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1216 1248 := (join (join (join (sound hosts1216) (sound hosts1220)) (join (sound hosts1224) (sound hosts1228))) (join (join (sound hosts1232) (sound hosts1236)) (join (sound hosts1240) (sound hosts1244))))
end TuranK4Minus.ClassChecks7.B38
