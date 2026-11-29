import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B116
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3712 : run (FastHost.check) 3712 4 = true := by decide +kernel
private theorem hosts3716 : run (FastHost.check) 3716 4 = true := by decide +kernel
private theorem hosts3720 : run (FastHost.check) 3720 4 = true := by decide +kernel
private theorem hosts3724 : run (FastHost.check) 3724 4 = true := by decide +kernel
private theorem hosts3728 : run (FastHost.check) 3728 4 = true := by decide +kernel
private theorem hosts3732 : run (FastHost.check) 3732 4 = true := by decide +kernel
private theorem hosts3736 : run (FastHost.check) 3736 4 = true := by decide +kernel
private theorem hosts3740 : run (FastHost.check) 3740 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3712 3744 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3712) (sound hosts3716)) (join (sound hosts3720) (sound hosts3724))) (join (join (sound hosts3728) (sound hosts3732)) (join (sound hosts3736) (sound hosts3740)))) : Span (FastHost.check) 3712 3744) i lo hi
end TuranK4Minus.ClassChecks7.B116
