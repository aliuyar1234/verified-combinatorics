import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B238
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7616 : run (FastHost.check) 7616 4 = true := by decide +kernel
private theorem hosts7620 : run (FastHost.check) 7620 4 = true := by decide +kernel
private theorem hosts7624 : run (FastHost.check) 7624 4 = true := by decide +kernel
private theorem hosts7628 : run (FastHost.check) 7628 4 = true := by decide +kernel
private theorem hosts7632 : run (FastHost.check) 7632 4 = true := by decide +kernel
private theorem hosts7636 : run (FastHost.check) 7636 4 = true := by decide +kernel
private theorem hosts7640 : run (FastHost.check) 7640 4 = true := by decide +kernel
private theorem hosts7644 : run (FastHost.check) 7644 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7616 7648 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7616) (sound hosts7620)) (join (sound hosts7624) (sound hosts7628))) (join (join (sound hosts7632) (sound hosts7636)) (join (sound hosts7640) (sound hosts7644)))) : Span (FastHost.check) 7616 7648) i lo hi
end TuranK4Minus.ClassChecks7.B238
