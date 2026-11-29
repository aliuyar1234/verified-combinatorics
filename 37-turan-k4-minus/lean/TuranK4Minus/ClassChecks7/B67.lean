import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B67
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2144 : run (hostOK) 2144 4 = true := by decide +kernel
private theorem hosts2148 : run (hostOK) 2148 4 = true := by decide +kernel
private theorem hosts2152 : run (hostOK) 2152 4 = true := by decide +kernel
private theorem hosts2156 : run (hostOK) 2156 4 = true := by decide +kernel
private theorem hosts2160 : run (hostOK) 2160 4 = true := by decide +kernel
private theorem hosts2164 : run (hostOK) 2164 4 = true := by decide +kernel
private theorem hosts2168 : run (hostOK) 2168 4 = true := by decide +kernel
private theorem hosts2172 : run (hostOK) 2172 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2144 2176 := (join (join (join (sound hosts2144) (sound hosts2148)) (join (sound hosts2152) (sound hosts2156))) (join (join (sound hosts2160) (sound hosts2164)) (join (sound hosts2168) (sound hosts2172))))
end TuranK4Minus.ClassChecks7.B67
