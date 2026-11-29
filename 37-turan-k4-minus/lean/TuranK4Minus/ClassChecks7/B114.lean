import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B114
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3648 : run (FastHost.check) 3648 4 = true := by decide +kernel
private theorem hosts3652 : run (FastHost.check) 3652 4 = true := by decide +kernel
private theorem hosts3656 : run (FastHost.check) 3656 4 = true := by decide +kernel
private theorem hosts3660 : run (FastHost.check) 3660 4 = true := by decide +kernel
private theorem hosts3664 : run (FastHost.check) 3664 4 = true := by decide +kernel
private theorem hosts3668 : run (FastHost.check) 3668 4 = true := by decide +kernel
private theorem hosts3672 : run (FastHost.check) 3672 4 = true := by decide +kernel
private theorem hosts3676 : run (FastHost.check) 3676 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3648 3680 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3648) (sound hosts3652)) (join (sound hosts3656) (sound hosts3660))) (join (join (sound hosts3664) (sound hosts3668)) (join (sound hosts3672) (sound hosts3676)))) : Span (FastHost.check) 3648 3680) i lo hi
end TuranK4Minus.ClassChecks7.B114
