import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B169
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5408 : run (FastHost.check) 5408 4 = true := by decide +kernel
private theorem hosts5412 : run (FastHost.check) 5412 4 = true := by decide +kernel
private theorem hosts5416 : run (FastHost.check) 5416 4 = true := by decide +kernel
private theorem hosts5420 : run (FastHost.check) 5420 4 = true := by decide +kernel
private theorem hosts5424 : run (FastHost.check) 5424 4 = true := by decide +kernel
private theorem hosts5428 : run (FastHost.check) 5428 4 = true := by decide +kernel
private theorem hosts5432 : run (FastHost.check) 5432 4 = true := by decide +kernel
private theorem hosts5436 : run (FastHost.check) 5436 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5408 5440 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5408) (sound hosts5412)) (join (sound hosts5416) (sound hosts5420))) (join (join (sound hosts5424) (sound hosts5428)) (join (sound hosts5432) (sound hosts5436)))) : Span (FastHost.check) 5408 5440) i lo hi
end TuranK4Minus.ClassChecks7.B169
