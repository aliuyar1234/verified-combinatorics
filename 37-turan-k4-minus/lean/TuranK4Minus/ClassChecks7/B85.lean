import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B85
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2720 : run (FastHost.check) 2720 4 = true := by decide +kernel
private theorem hosts2724 : run (FastHost.check) 2724 4 = true := by decide +kernel
private theorem hosts2728 : run (FastHost.check) 2728 4 = true := by decide +kernel
private theorem hosts2732 : run (FastHost.check) 2732 4 = true := by decide +kernel
private theorem hosts2736 : run (FastHost.check) 2736 4 = true := by decide +kernel
private theorem hosts2740 : run (FastHost.check) 2740 4 = true := by decide +kernel
private theorem hosts2744 : run (FastHost.check) 2744 4 = true := by decide +kernel
private theorem hosts2748 : run (FastHost.check) 2748 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2720 2752 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2720) (sound hosts2724)) (join (sound hosts2728) (sound hosts2732))) (join (join (sound hosts2736) (sound hosts2740)) (join (sound hosts2744) (sound hosts2748)))) : Span (FastHost.check) 2720 2752) i lo hi
end TuranK4Minus.ClassChecks7.B85
