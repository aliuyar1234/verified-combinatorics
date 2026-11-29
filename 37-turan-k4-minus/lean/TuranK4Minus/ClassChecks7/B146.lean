import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B146
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4672 : run (FastHost.check) 4672 4 = true := by decide +kernel
private theorem hosts4676 : run (FastHost.check) 4676 4 = true := by decide +kernel
private theorem hosts4680 : run (FastHost.check) 4680 4 = true := by decide +kernel
private theorem hosts4684 : run (FastHost.check) 4684 4 = true := by decide +kernel
private theorem hosts4688 : run (FastHost.check) 4688 4 = true := by decide +kernel
private theorem hosts4692 : run (FastHost.check) 4692 4 = true := by decide +kernel
private theorem hosts4696 : run (FastHost.check) 4696 4 = true := by decide +kernel
private theorem hosts4700 : run (FastHost.check) 4700 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4672 4704 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4672) (sound hosts4676)) (join (sound hosts4680) (sound hosts4684))) (join (join (sound hosts4688) (sound hosts4692)) (join (sound hosts4696) (sound hosts4700)))) : Span (FastHost.check) 4672 4704) i lo hi
end TuranK4Minus.ClassChecks7.B146
