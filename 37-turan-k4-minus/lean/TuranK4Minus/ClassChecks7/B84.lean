import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B84
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2688 : run (FastHost.check) 2688 4 = true := by decide +kernel
private theorem hosts2692 : run (FastHost.check) 2692 4 = true := by decide +kernel
private theorem hosts2696 : run (FastHost.check) 2696 4 = true := by decide +kernel
private theorem hosts2700 : run (FastHost.check) 2700 4 = true := by decide +kernel
private theorem hosts2704 : run (FastHost.check) 2704 4 = true := by decide +kernel
private theorem hosts2708 : run (FastHost.check) 2708 4 = true := by decide +kernel
private theorem hosts2712 : run (FastHost.check) 2712 4 = true := by decide +kernel
private theorem hosts2716 : run (FastHost.check) 2716 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2688 2720 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2688) (sound hosts2692)) (join (sound hosts2696) (sound hosts2700))) (join (join (sound hosts2704) (sound hosts2708)) (join (sound hosts2712) (sound hosts2716)))) : Span (FastHost.check) 2688 2720) i lo hi
end TuranK4Minus.ClassChecks7.B84
