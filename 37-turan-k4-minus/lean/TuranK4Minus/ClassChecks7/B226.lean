import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B226
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7232 : run (FastHost.check) 7232 4 = true := by decide +kernel
private theorem hosts7236 : run (FastHost.check) 7236 4 = true := by decide +kernel
private theorem hosts7240 : run (FastHost.check) 7240 4 = true := by decide +kernel
private theorem hosts7244 : run (FastHost.check) 7244 4 = true := by decide +kernel
private theorem hosts7248 : run (FastHost.check) 7248 4 = true := by decide +kernel
private theorem hosts7252 : run (FastHost.check) 7252 4 = true := by decide +kernel
private theorem hosts7256 : run (FastHost.check) 7256 4 = true := by decide +kernel
private theorem hosts7260 : run (FastHost.check) 7260 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7232 7264 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7232) (sound hosts7236)) (join (sound hosts7240) (sound hosts7244))) (join (join (sound hosts7248) (sound hosts7252)) (join (sound hosts7256) (sound hosts7260)))) : Span (FastHost.check) 7232 7264) i lo hi
end TuranK4Minus.ClassChecks7.B226
