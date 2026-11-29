import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B182
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5824 : run (FastHost.check) 5824 4 = true := by decide +kernel
private theorem hosts5828 : run (FastHost.check) 5828 4 = true := by decide +kernel
private theorem hosts5832 : run (FastHost.check) 5832 4 = true := by decide +kernel
private theorem hosts5836 : run (FastHost.check) 5836 4 = true := by decide +kernel
private theorem hosts5840 : run (FastHost.check) 5840 4 = true := by decide +kernel
private theorem hosts5844 : run (FastHost.check) 5844 4 = true := by decide +kernel
private theorem hosts5848 : run (FastHost.check) 5848 4 = true := by decide +kernel
private theorem hosts5852 : run (FastHost.check) 5852 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5824 5856 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5824) (sound hosts5828)) (join (sound hosts5832) (sound hosts5836))) (join (join (sound hosts5840) (sound hosts5844)) (join (sound hosts5848) (sound hosts5852)))) : Span (FastHost.check) 5824 5856) i lo hi
end TuranK4Minus.ClassChecks7.B182
