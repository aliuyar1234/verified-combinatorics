import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B5
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts160 : run (hostOK) 160 4 = true := by decide +kernel
private theorem hosts164 : run (hostOK) 164 4 = true := by decide +kernel
private theorem hosts168 : run (hostOK) 168 4 = true := by decide +kernel
private theorem hosts172 : run (hostOK) 172 4 = true := by decide +kernel
private theorem hosts176 : run (hostOK) 176 4 = true := by decide +kernel
private theorem hosts180 : run (hostOK) 180 4 = true := by decide +kernel
private theorem hosts184 : run (hostOK) 184 4 = true := by decide +kernel
private theorem hosts188 : run (hostOK) 188 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 160 192 := (join (join (join (sound hosts160) (sound hosts164)) (join (sound hosts168) (sound hosts172))) (join (join (sound hosts176) (sound hosts180)) (join (sound hosts184) (sound hosts188))))
end TuranK4Minus.ClassChecks7.B5
