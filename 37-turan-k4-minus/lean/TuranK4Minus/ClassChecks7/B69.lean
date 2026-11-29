import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B69
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2208 : run (hostOK) 2208 4 = true := by decide +kernel
private theorem hosts2212 : run (hostOK) 2212 4 = true := by decide +kernel
private theorem hosts2216 : run (hostOK) 2216 4 = true := by decide +kernel
private theorem hosts2220 : run (hostOK) 2220 4 = true := by decide +kernel
private theorem hosts2224 : run (hostOK) 2224 4 = true := by decide +kernel
private theorem hosts2228 : run (hostOK) 2228 4 = true := by decide +kernel
private theorem hosts2232 : run (hostOK) 2232 4 = true := by decide +kernel
private theorem hosts2236 : run (hostOK) 2236 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2208 2240 := (join (join (join (sound hosts2208) (sound hosts2212)) (join (sound hosts2216) (sound hosts2220))) (join (join (sound hosts2224) (sound hosts2228)) (join (sound hosts2232) (sound hosts2236))))
end TuranK4Minus.ClassChecks7.B69
