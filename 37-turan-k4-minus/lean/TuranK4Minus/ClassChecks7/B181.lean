import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B181
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5792 : run (FastHost.check) 5792 4 = true := by decide +kernel
private theorem hosts5796 : run (FastHost.check) 5796 4 = true := by decide +kernel
private theorem hosts5800 : run (FastHost.check) 5800 4 = true := by decide +kernel
private theorem hosts5804 : run (FastHost.check) 5804 4 = true := by decide +kernel
private theorem hosts5808 : run (FastHost.check) 5808 4 = true := by decide +kernel
private theorem hosts5812 : run (FastHost.check) 5812 4 = true := by decide +kernel
private theorem hosts5816 : run (FastHost.check) 5816 4 = true := by decide +kernel
private theorem hosts5820 : run (FastHost.check) 5820 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5792 5824 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5792) (sound hosts5796)) (join (sound hosts5800) (sound hosts5804))) (join (join (sound hosts5808) (sound hosts5812)) (join (sound hosts5816) (sound hosts5820)))) : Span (FastHost.check) 5792 5824) i lo hi
end TuranK4Minus.ClassChecks7.B181
