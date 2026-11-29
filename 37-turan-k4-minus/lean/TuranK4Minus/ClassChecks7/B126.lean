import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B126
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4032 : run (FastHost.check) 4032 4 = true := by decide +kernel
private theorem hosts4036 : run (FastHost.check) 4036 4 = true := by decide +kernel
private theorem hosts4040 : run (FastHost.check) 4040 4 = true := by decide +kernel
private theorem hosts4044 : run (FastHost.check) 4044 4 = true := by decide +kernel
private theorem hosts4048 : run (FastHost.check) 4048 4 = true := by decide +kernel
private theorem hosts4052 : run (FastHost.check) 4052 4 = true := by decide +kernel
private theorem hosts4056 : run (FastHost.check) 4056 4 = true := by decide +kernel
private theorem hosts4060 : run (FastHost.check) 4060 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4032 4064 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4032) (sound hosts4036)) (join (sound hosts4040) (sound hosts4044))) (join (join (sound hosts4048) (sound hosts4052)) (join (sound hosts4056) (sound hosts4060)))) : Span (FastHost.check) 4032 4064) i lo hi
end TuranK4Minus.ClassChecks7.B126
