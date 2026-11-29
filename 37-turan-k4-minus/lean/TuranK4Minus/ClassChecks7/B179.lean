import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B179
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5728 : run (FastHost.check) 5728 4 = true := by decide +kernel
private theorem hosts5732 : run (FastHost.check) 5732 4 = true := by decide +kernel
private theorem hosts5736 : run (FastHost.check) 5736 4 = true := by decide +kernel
private theorem hosts5740 : run (FastHost.check) 5740 4 = true := by decide +kernel
private theorem hosts5744 : run (FastHost.check) 5744 4 = true := by decide +kernel
private theorem hosts5748 : run (FastHost.check) 5748 4 = true := by decide +kernel
private theorem hosts5752 : run (FastHost.check) 5752 4 = true := by decide +kernel
private theorem hosts5756 : run (FastHost.check) 5756 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5728 5760 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5728) (sound hosts5732)) (join (sound hosts5736) (sound hosts5740))) (join (join (sound hosts5744) (sound hosts5748)) (join (sound hosts5752) (sound hosts5756)))) : Span (FastHost.check) 5728 5760) i lo hi
end TuranK4Minus.ClassChecks7.B179
