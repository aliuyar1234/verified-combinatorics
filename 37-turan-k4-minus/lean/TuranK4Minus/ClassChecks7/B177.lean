import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B177
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5664 : run (FastHost.check) 5664 4 = true := by decide +kernel
private theorem hosts5668 : run (FastHost.check) 5668 4 = true := by decide +kernel
private theorem hosts5672 : run (FastHost.check) 5672 4 = true := by decide +kernel
private theorem hosts5676 : run (FastHost.check) 5676 4 = true := by decide +kernel
private theorem hosts5680 : run (FastHost.check) 5680 4 = true := by decide +kernel
private theorem hosts5684 : run (FastHost.check) 5684 4 = true := by decide +kernel
private theorem hosts5688 : run (FastHost.check) 5688 4 = true := by decide +kernel
private theorem hosts5692 : run (FastHost.check) 5692 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5664 5696 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5664) (sound hosts5668)) (join (sound hosts5672) (sound hosts5676))) (join (join (sound hosts5680) (sound hosts5684)) (join (sound hosts5688) (sound hosts5692)))) : Span (FastHost.check) 5664 5696) i lo hi
end TuranK4Minus.ClassChecks7.B177
