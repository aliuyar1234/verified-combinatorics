import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B113
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3616 : run (FastHost.check) 3616 4 = true := by decide +kernel
private theorem hosts3620 : run (FastHost.check) 3620 4 = true := by decide +kernel
private theorem hosts3624 : run (FastHost.check) 3624 4 = true := by decide +kernel
private theorem hosts3628 : run (FastHost.check) 3628 4 = true := by decide +kernel
private theorem hosts3632 : run (FastHost.check) 3632 4 = true := by decide +kernel
private theorem hosts3636 : run (FastHost.check) 3636 4 = true := by decide +kernel
private theorem hosts3640 : run (FastHost.check) 3640 4 = true := by decide +kernel
private theorem hosts3644 : run (FastHost.check) 3644 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3616 3648 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3616) (sound hosts3620)) (join (sound hosts3624) (sound hosts3628))) (join (join (sound hosts3632) (sound hosts3636)) (join (sound hosts3640) (sound hosts3644)))) : Span (FastHost.check) 3616 3648) i lo hi
end TuranK4Minus.ClassChecks7.B113
