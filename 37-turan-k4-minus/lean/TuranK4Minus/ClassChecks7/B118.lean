import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B118
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3776 : run (FastHost.check) 3776 4 = true := by decide +kernel
private theorem hosts3780 : run (FastHost.check) 3780 4 = true := by decide +kernel
private theorem hosts3784 : run (FastHost.check) 3784 4 = true := by decide +kernel
private theorem hosts3788 : run (FastHost.check) 3788 4 = true := by decide +kernel
private theorem hosts3792 : run (FastHost.check) 3792 4 = true := by decide +kernel
private theorem hosts3796 : run (FastHost.check) 3796 4 = true := by decide +kernel
private theorem hosts3800 : run (FastHost.check) 3800 4 = true := by decide +kernel
private theorem hosts3804 : run (FastHost.check) 3804 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3776 3808 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3776) (sound hosts3780)) (join (sound hosts3784) (sound hosts3788))) (join (join (sound hosts3792) (sound hosts3796)) (join (sound hosts3800) (sound hosts3804)))) : Span (FastHost.check) 3776 3808) i lo hi
end TuranK4Minus.ClassChecks7.B118
