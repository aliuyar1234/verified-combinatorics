import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B65
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2080 : run (hostOK) 2080 4 = true := by decide +kernel
private theorem hosts2084 : run (hostOK) 2084 4 = true := by decide +kernel
private theorem hosts2088 : run (hostOK) 2088 4 = true := by decide +kernel
private theorem hosts2092 : run (hostOK) 2092 4 = true := by decide +kernel
private theorem hosts2096 : run (hostOK) 2096 4 = true := by decide +kernel
private theorem hosts2100 : run (hostOK) 2100 4 = true := by decide +kernel
private theorem hosts2104 : run (hostOK) 2104 4 = true := by decide +kernel
private theorem hosts2108 : run (hostOK) 2108 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2080 2112 := (join (join (join (sound hosts2080) (sound hosts2084)) (join (sound hosts2088) (sound hosts2092))) (join (join (sound hosts2096) (sound hosts2100)) (join (sound hosts2104) (sound hosts2108))))
end TuranK4Minus.ClassChecks7.B65
