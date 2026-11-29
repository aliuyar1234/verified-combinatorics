import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B210
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6720 : run (FastHost.check) 6720 4 = true := by decide +kernel
private theorem hosts6724 : run (FastHost.check) 6724 4 = true := by decide +kernel
private theorem hosts6728 : run (FastHost.check) 6728 4 = true := by decide +kernel
private theorem hosts6732 : run (FastHost.check) 6732 4 = true := by decide +kernel
private theorem hosts6736 : run (FastHost.check) 6736 4 = true := by decide +kernel
private theorem hosts6740 : run (FastHost.check) 6740 4 = true := by decide +kernel
private theorem hosts6744 : run (FastHost.check) 6744 4 = true := by decide +kernel
private theorem hosts6748 : run (FastHost.check) 6748 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6720 6752 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6720) (sound hosts6724)) (join (sound hosts6728) (sound hosts6732))) (join (join (sound hosts6736) (sound hosts6740)) (join (sound hosts6744) (sound hosts6748)))) : Span (FastHost.check) 6720 6752) i lo hi
end TuranK4Minus.ClassChecks7.B210
