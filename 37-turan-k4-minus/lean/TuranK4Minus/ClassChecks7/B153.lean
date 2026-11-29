import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B153
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4896 : run (FastHost.check) 4896 4 = true := by decide +kernel
private theorem hosts4900 : run (FastHost.check) 4900 4 = true := by decide +kernel
private theorem hosts4904 : run (FastHost.check) 4904 4 = true := by decide +kernel
private theorem hosts4908 : run (FastHost.check) 4908 4 = true := by decide +kernel
private theorem hosts4912 : run (FastHost.check) 4912 4 = true := by decide +kernel
private theorem hosts4916 : run (FastHost.check) 4916 4 = true := by decide +kernel
private theorem hosts4920 : run (FastHost.check) 4920 4 = true := by decide +kernel
private theorem hosts4924 : run (FastHost.check) 4924 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4896 4928 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4896) (sound hosts4900)) (join (sound hosts4904) (sound hosts4908))) (join (join (sound hosts4912) (sound hosts4916)) (join (sound hosts4920) (sound hosts4924)))) : Span (FastHost.check) 4896 4928) i lo hi
end TuranK4Minus.ClassChecks7.B153
