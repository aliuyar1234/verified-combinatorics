import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B35
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1120 : run (hostOK) 1120 4 = true := by decide +kernel
private theorem hosts1124 : run (hostOK) 1124 4 = true := by decide +kernel
private theorem hosts1128 : run (hostOK) 1128 4 = true := by decide +kernel
private theorem hosts1132 : run (hostOK) 1132 4 = true := by decide +kernel
private theorem hosts1136 : run (hostOK) 1136 4 = true := by decide +kernel
private theorem hosts1140 : run (hostOK) 1140 4 = true := by decide +kernel
private theorem hosts1144 : run (hostOK) 1144 4 = true := by decide +kernel
private theorem hosts1148 : run (hostOK) 1148 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1120 1152 := (join (join (join (sound hosts1120) (sound hosts1124)) (join (sound hosts1128) (sound hosts1132))) (join (join (sound hosts1136) (sound hosts1140)) (join (sound hosts1144) (sound hosts1148))))
end TuranK4Minus.ClassChecks7.B35
