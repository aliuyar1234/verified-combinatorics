import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B115
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3680 : run (FastHost.check) 3680 4 = true := by decide +kernel
private theorem hosts3684 : run (FastHost.check) 3684 4 = true := by decide +kernel
private theorem hosts3688 : run (FastHost.check) 3688 4 = true := by decide +kernel
private theorem hosts3692 : run (FastHost.check) 3692 4 = true := by decide +kernel
private theorem hosts3696 : run (FastHost.check) 3696 4 = true := by decide +kernel
private theorem hosts3700 : run (FastHost.check) 3700 4 = true := by decide +kernel
private theorem hosts3704 : run (FastHost.check) 3704 4 = true := by decide +kernel
private theorem hosts3708 : run (FastHost.check) 3708 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3680 3712 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3680) (sound hosts3684)) (join (sound hosts3688) (sound hosts3692))) (join (join (sound hosts3696) (sound hosts3700)) (join (sound hosts3704) (sound hosts3708)))) : Span (FastHost.check) 3680 3712) i lo hi
end TuranK4Minus.ClassChecks7.B115
