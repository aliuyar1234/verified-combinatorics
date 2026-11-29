import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B168
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5376 : run (FastHost.check) 5376 4 = true := by decide +kernel
private theorem hosts5380 : run (FastHost.check) 5380 4 = true := by decide +kernel
private theorem hosts5384 : run (FastHost.check) 5384 4 = true := by decide +kernel
private theorem hosts5388 : run (FastHost.check) 5388 4 = true := by decide +kernel
private theorem hosts5392 : run (FastHost.check) 5392 4 = true := by decide +kernel
private theorem hosts5396 : run (FastHost.check) 5396 4 = true := by decide +kernel
private theorem hosts5400 : run (FastHost.check) 5400 4 = true := by decide +kernel
private theorem hosts5404 : run (FastHost.check) 5404 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5376 5408 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5376) (sound hosts5380)) (join (sound hosts5384) (sound hosts5388))) (join (join (sound hosts5392) (sound hosts5396)) (join (sound hosts5400) (sound hosts5404)))) : Span (FastHost.check) 5376 5408) i lo hi
end TuranK4Minus.ClassChecks7.B168
