import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B36
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1152 : run (hostOK) 1152 4 = true := by decide +kernel
private theorem hosts1156 : run (hostOK) 1156 4 = true := by decide +kernel
private theorem hosts1160 : run (hostOK) 1160 4 = true := by decide +kernel
private theorem hosts1164 : run (hostOK) 1164 4 = true := by decide +kernel
private theorem hosts1168 : run (hostOK) 1168 4 = true := by decide +kernel
private theorem hosts1172 : run (hostOK) 1172 4 = true := by decide +kernel
private theorem hosts1176 : run (hostOK) 1176 4 = true := by decide +kernel
private theorem hosts1180 : run (hostOK) 1180 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1152 1184 := (join (join (join (sound hosts1152) (sound hosts1156)) (join (sound hosts1160) (sound hosts1164))) (join (join (sound hosts1168) (sound hosts1172)) (join (sound hosts1176) (sound hosts1180))))
end TuranK4Minus.ClassChecks7.B36
