import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B34
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1088 : run (hostOK) 1088 4 = true := by decide +kernel
private theorem hosts1092 : run (hostOK) 1092 4 = true := by decide +kernel
private theorem hosts1096 : run (hostOK) 1096 4 = true := by decide +kernel
private theorem hosts1100 : run (hostOK) 1100 4 = true := by decide +kernel
private theorem hosts1104 : run (hostOK) 1104 4 = true := by decide +kernel
private theorem hosts1108 : run (hostOK) 1108 4 = true := by decide +kernel
private theorem hosts1112 : run (hostOK) 1112 4 = true := by decide +kernel
private theorem hosts1116 : run (hostOK) 1116 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1088 1120 := (join (join (join (sound hosts1088) (sound hosts1092)) (join (sound hosts1096) (sound hosts1100))) (join (join (sound hosts1104) (sound hosts1108)) (join (sound hosts1112) (sound hosts1116))))
end TuranK4Minus.ClassChecks7.B34
