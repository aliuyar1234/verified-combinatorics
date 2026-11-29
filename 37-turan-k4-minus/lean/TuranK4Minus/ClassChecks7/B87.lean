import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B87
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2784 : run (FastHost.check) 2784 4 = true := by decide +kernel
private theorem hosts2788 : run (FastHost.check) 2788 4 = true := by decide +kernel
private theorem hosts2792 : run (FastHost.check) 2792 4 = true := by decide +kernel
private theorem hosts2796 : run (FastHost.check) 2796 4 = true := by decide +kernel
private theorem hosts2800 : run (FastHost.check) 2800 4 = true := by decide +kernel
private theorem hosts2804 : run (FastHost.check) 2804 4 = true := by decide +kernel
private theorem hosts2808 : run (FastHost.check) 2808 4 = true := by decide +kernel
private theorem hosts2812 : run (FastHost.check) 2812 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2784 2816 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2784) (sound hosts2788)) (join (sound hosts2792) (sound hosts2796))) (join (join (sound hosts2800) (sound hosts2804)) (join (sound hosts2808) (sound hosts2812)))) : Span (FastHost.check) 2784 2816) i lo hi
end TuranK4Minus.ClassChecks7.B87
