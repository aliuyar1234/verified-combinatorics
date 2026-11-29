import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B117
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3744 : run (FastHost.check) 3744 4 = true := by decide +kernel
private theorem hosts3748 : run (FastHost.check) 3748 4 = true := by decide +kernel
private theorem hosts3752 : run (FastHost.check) 3752 4 = true := by decide +kernel
private theorem hosts3756 : run (FastHost.check) 3756 4 = true := by decide +kernel
private theorem hosts3760 : run (FastHost.check) 3760 4 = true := by decide +kernel
private theorem hosts3764 : run (FastHost.check) 3764 4 = true := by decide +kernel
private theorem hosts3768 : run (FastHost.check) 3768 4 = true := by decide +kernel
private theorem hosts3772 : run (FastHost.check) 3772 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3744 3776 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3744) (sound hosts3748)) (join (sound hosts3752) (sound hosts3756))) (join (join (sound hosts3760) (sound hosts3764)) (join (sound hosts3768) (sound hosts3772)))) : Span (FastHost.check) 3744 3776) i lo hi
end TuranK4Minus.ClassChecks7.B117
