import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B39
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1248 : run (hostOK) 1248 4 = true := by decide +kernel
private theorem hosts1252 : run (hostOK) 1252 4 = true := by decide +kernel
private theorem hosts1256 : run (hostOK) 1256 4 = true := by decide +kernel
private theorem hosts1260 : run (hostOK) 1260 4 = true := by decide +kernel
private theorem hosts1264 : run (hostOK) 1264 4 = true := by decide +kernel
private theorem hosts1268 : run (hostOK) 1268 4 = true := by decide +kernel
private theorem hosts1272 : run (hostOK) 1272 4 = true := by decide +kernel
private theorem hosts1276 : run (hostOK) 1276 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1248 1280 := (join (join (join (sound hosts1248) (sound hosts1252)) (join (sound hosts1256) (sound hosts1260))) (join (join (sound hosts1264) (sound hosts1268)) (join (sound hosts1272) (sound hosts1276))))
end TuranK4Minus.ClassChecks7.B39
