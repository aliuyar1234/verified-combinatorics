import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B66
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2112 : run (hostOK) 2112 4 = true := by decide +kernel
private theorem hosts2116 : run (hostOK) 2116 4 = true := by decide +kernel
private theorem hosts2120 : run (hostOK) 2120 4 = true := by decide +kernel
private theorem hosts2124 : run (hostOK) 2124 4 = true := by decide +kernel
private theorem hosts2128 : run (hostOK) 2128 4 = true := by decide +kernel
private theorem hosts2132 : run (hostOK) 2132 4 = true := by decide +kernel
private theorem hosts2136 : run (hostOK) 2136 4 = true := by decide +kernel
private theorem hosts2140 : run (hostOK) 2140 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2112 2144 := (join (join (join (sound hosts2112) (sound hosts2116)) (join (sound hosts2120) (sound hosts2124))) (join (join (sound hosts2128) (sound hosts2132)) (join (sound hosts2136) (sound hosts2140))))
end TuranK4Minus.ClassChecks7.B66
