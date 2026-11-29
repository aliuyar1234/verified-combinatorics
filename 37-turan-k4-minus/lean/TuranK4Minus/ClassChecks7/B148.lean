import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B148
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4736 : run (FastHost.check) 4736 4 = true := by decide +kernel
private theorem hosts4740 : run (FastHost.check) 4740 4 = true := by decide +kernel
private theorem hosts4744 : run (FastHost.check) 4744 4 = true := by decide +kernel
private theorem hosts4748 : run (FastHost.check) 4748 4 = true := by decide +kernel
private theorem hosts4752 : run (FastHost.check) 4752 4 = true := by decide +kernel
private theorem hosts4756 : run (FastHost.check) 4756 4 = true := by decide +kernel
private theorem hosts4760 : run (FastHost.check) 4760 4 = true := by decide +kernel
private theorem hosts4764 : run (FastHost.check) 4764 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4736 4768 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4736) (sound hosts4740)) (join (sound hosts4744) (sound hosts4748))) (join (join (sound hosts4752) (sound hosts4756)) (join (sound hosts4760) (sound hosts4764)))) : Span (FastHost.check) 4736 4768) i lo hi
end TuranK4Minus.ClassChecks7.B148
