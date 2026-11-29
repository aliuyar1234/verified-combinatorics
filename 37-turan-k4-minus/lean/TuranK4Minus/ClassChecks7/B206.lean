import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B206
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6592 : run (FastHost.check) 6592 4 = true := by decide +kernel
private theorem hosts6596 : run (FastHost.check) 6596 4 = true := by decide +kernel
private theorem hosts6600 : run (FastHost.check) 6600 4 = true := by decide +kernel
private theorem hosts6604 : run (FastHost.check) 6604 4 = true := by decide +kernel
private theorem hosts6608 : run (FastHost.check) 6608 4 = true := by decide +kernel
private theorem hosts6612 : run (FastHost.check) 6612 4 = true := by decide +kernel
private theorem hosts6616 : run (FastHost.check) 6616 4 = true := by decide +kernel
private theorem hosts6620 : run (FastHost.check) 6620 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6592 6624 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6592) (sound hosts6596)) (join (sound hosts6600) (sound hosts6604))) (join (join (sound hosts6608) (sound hosts6612)) (join (sound hosts6616) (sound hosts6620)))) : Span (FastHost.check) 6592 6624) i lo hi
end TuranK4Minus.ClassChecks7.B206
