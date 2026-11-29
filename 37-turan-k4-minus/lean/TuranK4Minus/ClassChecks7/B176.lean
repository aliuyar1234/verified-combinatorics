import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B176
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5632 : run (FastHost.check) 5632 4 = true := by decide +kernel
private theorem hosts5636 : run (FastHost.check) 5636 4 = true := by decide +kernel
private theorem hosts5640 : run (FastHost.check) 5640 4 = true := by decide +kernel
private theorem hosts5644 : run (FastHost.check) 5644 4 = true := by decide +kernel
private theorem hosts5648 : run (FastHost.check) 5648 4 = true := by decide +kernel
private theorem hosts5652 : run (FastHost.check) 5652 4 = true := by decide +kernel
private theorem hosts5656 : run (FastHost.check) 5656 4 = true := by decide +kernel
private theorem hosts5660 : run (FastHost.check) 5660 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5632 5664 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5632) (sound hosts5636)) (join (sound hosts5640) (sound hosts5644))) (join (join (sound hosts5648) (sound hosts5652)) (join (sound hosts5656) (sound hosts5660)))) : Span (FastHost.check) 5632 5664) i lo hi
end TuranK4Minus.ClassChecks7.B176
