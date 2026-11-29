import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B208
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6656 : run (FastHost.check) 6656 4 = true := by decide +kernel
private theorem hosts6660 : run (FastHost.check) 6660 4 = true := by decide +kernel
private theorem hosts6664 : run (FastHost.check) 6664 4 = true := by decide +kernel
private theorem hosts6668 : run (FastHost.check) 6668 4 = true := by decide +kernel
private theorem hosts6672 : run (FastHost.check) 6672 4 = true := by decide +kernel
private theorem hosts6676 : run (FastHost.check) 6676 4 = true := by decide +kernel
private theorem hosts6680 : run (FastHost.check) 6680 4 = true := by decide +kernel
private theorem hosts6684 : run (FastHost.check) 6684 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6656 6688 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6656) (sound hosts6660)) (join (sound hosts6664) (sound hosts6668))) (join (join (sound hosts6672) (sound hosts6676)) (join (sound hosts6680) (sound hosts6684)))) : Span (FastHost.check) 6656 6688) i lo hi
end TuranK4Minus.ClassChecks7.B208
