import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B251
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8032 : run (FastHost.check) 8032 4 = true := by decide +kernel
private theorem hosts8036 : run (FastHost.check) 8036 4 = true := by decide +kernel
private theorem hosts8040 : run (FastHost.check) 8040 4 = true := by decide +kernel
private theorem hosts8044 : run (FastHost.check) 8044 4 = true := by decide +kernel
private theorem hosts8048 : run (FastHost.check) 8048 4 = true := by decide +kernel
private theorem hosts8052 : run (FastHost.check) 8052 4 = true := by decide +kernel
private theorem hosts8056 : run (FastHost.check) 8056 4 = true := by decide +kernel
private theorem hosts8060 : run (FastHost.check) 8060 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 8032 8064 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts8032) (sound hosts8036)) (join (sound hosts8040) (sound hosts8044))) (join (join (sound hosts8048) (sound hosts8052)) (join (sound hosts8056) (sound hosts8060)))) : Span (FastHost.check) 8032 8064) i lo hi
end TuranK4Minus.ClassChecks7.B251
