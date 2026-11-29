import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B149
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4768 : run (FastHost.check) 4768 4 = true := by decide +kernel
private theorem hosts4772 : run (FastHost.check) 4772 4 = true := by decide +kernel
private theorem hosts4776 : run (FastHost.check) 4776 4 = true := by decide +kernel
private theorem hosts4780 : run (FastHost.check) 4780 4 = true := by decide +kernel
private theorem hosts4784 : run (FastHost.check) 4784 4 = true := by decide +kernel
private theorem hosts4788 : run (FastHost.check) 4788 4 = true := by decide +kernel
private theorem hosts4792 : run (FastHost.check) 4792 4 = true := by decide +kernel
private theorem hosts4796 : run (FastHost.check) 4796 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4768 4800 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4768) (sound hosts4772)) (join (sound hosts4776) (sound hosts4780))) (join (join (sound hosts4784) (sound hosts4788)) (join (sound hosts4792) (sound hosts4796)))) : Span (FastHost.check) 4768 4800) i lo hi
end TuranK4Minus.ClassChecks7.B149
