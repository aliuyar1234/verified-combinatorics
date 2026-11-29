import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B68
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2176 : run (hostOK) 2176 4 = true := by decide +kernel
private theorem hosts2180 : run (hostOK) 2180 4 = true := by decide +kernel
private theorem hosts2184 : run (hostOK) 2184 4 = true := by decide +kernel
private theorem hosts2188 : run (hostOK) 2188 4 = true := by decide +kernel
private theorem hosts2192 : run (hostOK) 2192 4 = true := by decide +kernel
private theorem hosts2196 : run (hostOK) 2196 4 = true := by decide +kernel
private theorem hosts2200 : run (hostOK) 2200 4 = true := by decide +kernel
private theorem hosts2204 : run (hostOK) 2204 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2176 2208 := (join (join (join (sound hosts2176) (sound hosts2180)) (join (sound hosts2184) (sound hosts2188))) (join (join (sound hosts2192) (sound hosts2196)) (join (sound hosts2200) (sound hosts2204))))
end TuranK4Minus.ClassChecks7.B68
