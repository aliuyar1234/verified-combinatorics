import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B242
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7744 : run (FastHost.check) 7744 4 = true := by decide +kernel
private theorem hosts7748 : run (FastHost.check) 7748 4 = true := by decide +kernel
private theorem hosts7752 : run (FastHost.check) 7752 4 = true := by decide +kernel
private theorem hosts7756 : run (FastHost.check) 7756 4 = true := by decide +kernel
private theorem hosts7760 : run (FastHost.check) 7760 4 = true := by decide +kernel
private theorem hosts7764 : run (FastHost.check) 7764 4 = true := by decide +kernel
private theorem hosts7768 : run (FastHost.check) 7768 4 = true := by decide +kernel
private theorem hosts7772 : run (FastHost.check) 7772 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7744 7776 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7744) (sound hosts7748)) (join (sound hosts7752) (sound hosts7756))) (join (join (sound hosts7760) (sound hosts7764)) (join (sound hosts7768) (sound hosts7772)))) : Span (FastHost.check) 7744 7776) i lo hi
end TuranK4Minus.ClassChecks7.B242
