import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B137
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4384 : run (FastHost.check) 4384 4 = true := by decide +kernel
private theorem hosts4388 : run (FastHost.check) 4388 4 = true := by decide +kernel
private theorem hosts4392 : run (FastHost.check) 4392 4 = true := by decide +kernel
private theorem hosts4396 : run (FastHost.check) 4396 4 = true := by decide +kernel
private theorem hosts4400 : run (FastHost.check) 4400 4 = true := by decide +kernel
private theorem hosts4404 : run (FastHost.check) 4404 4 = true := by decide +kernel
private theorem hosts4408 : run (FastHost.check) 4408 4 = true := by decide +kernel
private theorem hosts4412 : run (FastHost.check) 4412 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4384 4416 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4384) (sound hosts4388)) (join (sound hosts4392) (sound hosts4396))) (join (join (sound hosts4400) (sound hosts4404)) (join (sound hosts4408) (sound hosts4412)))) : Span (FastHost.check) 4384 4416) i lo hi
end TuranK4Minus.ClassChecks7.B137
