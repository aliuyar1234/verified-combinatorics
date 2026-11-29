import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B4
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts128 : run (hostOK) 128 4 = true := by decide +kernel
private theorem hosts132 : run (hostOK) 132 4 = true := by decide +kernel
private theorem hosts136 : run (hostOK) 136 4 = true := by decide +kernel
private theorem hosts140 : run (hostOK) 140 4 = true := by decide +kernel
private theorem hosts144 : run (hostOK) 144 4 = true := by decide +kernel
private theorem hosts148 : run (hostOK) 148 4 = true := by decide +kernel
private theorem hosts152 : run (hostOK) 152 4 = true := by decide +kernel
private theorem hosts156 : run (hostOK) 156 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 128 160 := (join (join (join (sound hosts128) (sound hosts132)) (join (sound hosts136) (sound hosts140))) (join (join (sound hosts144) (sound hosts148)) (join (sound hosts152) (sound hosts156))))
end TuranK4Minus.ClassChecks7.B4
