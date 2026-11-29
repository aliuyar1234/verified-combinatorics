import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B33
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1056 : run (hostOK) 1056 4 = true := by decide +kernel
private theorem hosts1060 : run (hostOK) 1060 4 = true := by decide +kernel
private theorem hosts1064 : run (hostOK) 1064 4 = true := by decide +kernel
private theorem hosts1068 : run (hostOK) 1068 4 = true := by decide +kernel
private theorem hosts1072 : run (hostOK) 1072 4 = true := by decide +kernel
private theorem hosts1076 : run (hostOK) 1076 4 = true := by decide +kernel
private theorem hosts1080 : run (hostOK) 1080 4 = true := by decide +kernel
private theorem hosts1084 : run (hostOK) 1084 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1056 1088 := (join (join (join (sound hosts1056) (sound hosts1060)) (join (sound hosts1064) (sound hosts1068))) (join (join (sound hosts1072) (sound hosts1076)) (join (sound hosts1080) (sound hosts1084))))
end TuranK4Minus.ClassChecks7.B33
