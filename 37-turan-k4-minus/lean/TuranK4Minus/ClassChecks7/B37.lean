import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B37
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1184 : run (hostOK) 1184 4 = true := by decide +kernel
private theorem hosts1188 : run (hostOK) 1188 4 = true := by decide +kernel
private theorem hosts1192 : run (hostOK) 1192 4 = true := by decide +kernel
private theorem hosts1196 : run (hostOK) 1196 4 = true := by decide +kernel
private theorem hosts1200 : run (hostOK) 1200 4 = true := by decide +kernel
private theorem hosts1204 : run (hostOK) 1204 4 = true := by decide +kernel
private theorem hosts1208 : run (hostOK) 1208 4 = true := by decide +kernel
private theorem hosts1212 : run (hostOK) 1212 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1184 1216 := (join (join (join (sound hosts1184) (sound hosts1188)) (join (sound hosts1192) (sound hosts1196))) (join (join (sound hosts1200) (sound hosts1204)) (join (sound hosts1208) (sound hosts1212))))
end TuranK4Minus.ClassChecks7.B37
