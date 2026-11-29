import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B241
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7712 : run (FastHost.check) 7712 4 = true := by decide +kernel
private theorem hosts7716 : run (FastHost.check) 7716 4 = true := by decide +kernel
private theorem hosts7720 : run (FastHost.check) 7720 4 = true := by decide +kernel
private theorem hosts7724 : run (FastHost.check) 7724 4 = true := by decide +kernel
private theorem hosts7728 : run (FastHost.check) 7728 4 = true := by decide +kernel
private theorem hosts7732 : run (FastHost.check) 7732 4 = true := by decide +kernel
private theorem hosts7736 : run (FastHost.check) 7736 4 = true := by decide +kernel
private theorem hosts7740 : run (FastHost.check) 7740 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7712 7744 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7712) (sound hosts7716)) (join (sound hosts7720) (sound hosts7724))) (join (join (sound hosts7728) (sound hosts7732)) (join (sound hosts7736) (sound hosts7740)))) : Span (FastHost.check) 7712 7744) i lo hi
end TuranK4Minus.ClassChecks7.B241
