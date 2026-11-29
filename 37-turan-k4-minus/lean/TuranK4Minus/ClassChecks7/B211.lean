import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B211
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6752 : run (FastHost.check) 6752 4 = true := by decide +kernel
private theorem hosts6756 : run (FastHost.check) 6756 4 = true := by decide +kernel
private theorem hosts6760 : run (FastHost.check) 6760 4 = true := by decide +kernel
private theorem hosts6764 : run (FastHost.check) 6764 4 = true := by decide +kernel
private theorem hosts6768 : run (FastHost.check) 6768 4 = true := by decide +kernel
private theorem hosts6772 : run (FastHost.check) 6772 4 = true := by decide +kernel
private theorem hosts6776 : run (FastHost.check) 6776 4 = true := by decide +kernel
private theorem hosts6780 : run (FastHost.check) 6780 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6752 6784 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6752) (sound hosts6756)) (join (sound hosts6760) (sound hosts6764))) (join (join (sound hosts6768) (sound hosts6772)) (join (sound hosts6776) (sound hosts6780)))) : Span (FastHost.check) 6752 6784) i lo hi
end TuranK4Minus.ClassChecks7.B211
