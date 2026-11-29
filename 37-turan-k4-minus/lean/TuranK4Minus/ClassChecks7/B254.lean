import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B254
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8128 : run (FastHost.check) 8128 4 = true := by decide +kernel
private theorem hosts8132 : run (FastHost.check) 8132 4 = true := by decide +kernel
private theorem hosts8136 : run (FastHost.check) 8136 4 = true := by decide +kernel
private theorem hosts8140 : run (FastHost.check) 8140 4 = true := by decide +kernel
private theorem hosts8144 : run (FastHost.check) 8144 4 = true := by decide +kernel
private theorem hosts8148 : run (FastHost.check) 8148 4 = true := by decide +kernel
private theorem hosts8152 : run (FastHost.check) 8152 4 = true := by decide +kernel
private theorem hosts8156 : run (FastHost.check) 8156 1 = true := by decide +kernel
theorem hosts : Span (hostOK) 8128 8157 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts8128) (sound hosts8132)) (join (sound hosts8136) (sound hosts8140))) (join (join (sound hosts8144) (sound hosts8148)) (join (sound hosts8152) (sound hosts8156)))) : Span (FastHost.check) 8128 8157) i lo hi
end TuranK4Minus.ClassChecks7.B254
