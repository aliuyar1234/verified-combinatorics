import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B180
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5760 : run (FastHost.check) 5760 4 = true := by decide +kernel
private theorem hosts5764 : run (FastHost.check) 5764 4 = true := by decide +kernel
private theorem hosts5768 : run (FastHost.check) 5768 4 = true := by decide +kernel
private theorem hosts5772 : run (FastHost.check) 5772 4 = true := by decide +kernel
private theorem hosts5776 : run (FastHost.check) 5776 4 = true := by decide +kernel
private theorem hosts5780 : run (FastHost.check) 5780 4 = true := by decide +kernel
private theorem hosts5784 : run (FastHost.check) 5784 4 = true := by decide +kernel
private theorem hosts5788 : run (FastHost.check) 5788 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5760 5792 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5760) (sound hosts5764)) (join (sound hosts5768) (sound hosts5772))) (join (join (sound hosts5776) (sound hosts5780)) (join (sound hosts5784) (sound hosts5788)))) : Span (FastHost.check) 5760 5792) i lo hi
end TuranK4Minus.ClassChecks7.B180
