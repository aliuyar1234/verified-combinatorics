import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B143
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4576 : run (FastHost.check) 4576 4 = true := by decide +kernel
private theorem hosts4580 : run (FastHost.check) 4580 4 = true := by decide +kernel
private theorem hosts4584 : run (FastHost.check) 4584 4 = true := by decide +kernel
private theorem hosts4588 : run (FastHost.check) 4588 4 = true := by decide +kernel
private theorem hosts4592 : run (FastHost.check) 4592 4 = true := by decide +kernel
private theorem hosts4596 : run (FastHost.check) 4596 4 = true := by decide +kernel
private theorem hosts4600 : run (FastHost.check) 4600 4 = true := by decide +kernel
private theorem hosts4604 : run (FastHost.check) 4604 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4576 4608 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4576) (sound hosts4580)) (join (sound hosts4584) (sound hosts4588))) (join (join (sound hosts4592) (sound hosts4596)) (join (sound hosts4600) (sound hosts4604)))) : Span (FastHost.check) 4576 4608) i lo hi
end TuranK4Minus.ClassChecks7.B143
