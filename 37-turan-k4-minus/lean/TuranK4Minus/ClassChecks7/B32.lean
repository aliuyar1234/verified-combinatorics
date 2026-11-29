import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B32
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1024 : run (hostOK) 1024 4 = true := by decide +kernel
private theorem hosts1028 : run (hostOK) 1028 4 = true := by decide +kernel
private theorem hosts1032 : run (hostOK) 1032 4 = true := by decide +kernel
private theorem hosts1036 : run (hostOK) 1036 4 = true := by decide +kernel
private theorem hosts1040 : run (hostOK) 1040 4 = true := by decide +kernel
private theorem hosts1044 : run (hostOK) 1044 4 = true := by decide +kernel
private theorem hosts1048 : run (hostOK) 1048 4 = true := by decide +kernel
private theorem hosts1052 : run (hostOK) 1052 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1024 1056 := (join (join (join (sound hosts1024) (sound hosts1028)) (join (sound hosts1032) (sound hosts1036))) (join (join (sound hosts1040) (sound hosts1044)) (join (sound hosts1048) (sound hosts1052))))
end TuranK4Minus.ClassChecks7.B32
