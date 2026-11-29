import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B120
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3840 : run (FastHost.check) 3840 4 = true := by decide +kernel
private theorem hosts3844 : run (FastHost.check) 3844 4 = true := by decide +kernel
private theorem hosts3848 : run (FastHost.check) 3848 4 = true := by decide +kernel
private theorem hosts3852 : run (FastHost.check) 3852 4 = true := by decide +kernel
private theorem hosts3856 : run (FastHost.check) 3856 4 = true := by decide +kernel
private theorem hosts3860 : run (FastHost.check) 3860 4 = true := by decide +kernel
private theorem hosts3864 : run (FastHost.check) 3864 4 = true := by decide +kernel
private theorem hosts3868 : run (FastHost.check) 3868 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3840 3872 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3840) (sound hosts3844)) (join (sound hosts3848) (sound hosts3852))) (join (join (sound hosts3856) (sound hosts3860)) (join (sound hosts3864) (sound hosts3868)))) : Span (FastHost.check) 3840 3872) i lo hi
end TuranK4Minus.ClassChecks7.B120
