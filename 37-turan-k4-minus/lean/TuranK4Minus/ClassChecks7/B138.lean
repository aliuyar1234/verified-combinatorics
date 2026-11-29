import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B138
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4416 : run (FastHost.check) 4416 4 = true := by decide +kernel
private theorem hosts4420 : run (FastHost.check) 4420 4 = true := by decide +kernel
private theorem hosts4424 : run (FastHost.check) 4424 4 = true := by decide +kernel
private theorem hosts4428 : run (FastHost.check) 4428 4 = true := by decide +kernel
private theorem hosts4432 : run (FastHost.check) 4432 4 = true := by decide +kernel
private theorem hosts4436 : run (FastHost.check) 4436 4 = true := by decide +kernel
private theorem hosts4440 : run (FastHost.check) 4440 4 = true := by decide +kernel
private theorem hosts4444 : run (FastHost.check) 4444 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4416 4448 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4416) (sound hosts4420)) (join (sound hosts4424) (sound hosts4428))) (join (join (sound hosts4432) (sound hosts4436)) (join (sound hosts4440) (sound hosts4444)))) : Span (FastHost.check) 4416 4448) i lo hi
end TuranK4Minus.ClassChecks7.B138
