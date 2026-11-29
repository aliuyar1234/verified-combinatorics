import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B131
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4192 : run (FastHost.check) 4192 4 = true := by decide +kernel
private theorem hosts4196 : run (FastHost.check) 4196 4 = true := by decide +kernel
private theorem hosts4200 : run (FastHost.check) 4200 4 = true := by decide +kernel
private theorem hosts4204 : run (FastHost.check) 4204 4 = true := by decide +kernel
private theorem hosts4208 : run (FastHost.check) 4208 4 = true := by decide +kernel
private theorem hosts4212 : run (FastHost.check) 4212 4 = true := by decide +kernel
private theorem hosts4216 : run (FastHost.check) 4216 4 = true := by decide +kernel
private theorem hosts4220 : run (FastHost.check) 4220 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4192 4224 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4192) (sound hosts4196)) (join (sound hosts4200) (sound hosts4204))) (join (join (sound hosts4208) (sound hosts4212)) (join (sound hosts4216) (sound hosts4220)))) : Span (FastHost.check) 4192 4224) i lo hi
end TuranK4Minus.ClassChecks7.B131
