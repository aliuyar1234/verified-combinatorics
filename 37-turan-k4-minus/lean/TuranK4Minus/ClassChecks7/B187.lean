import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B187
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5984 : run (FastHost.check) 5984 4 = true := by decide +kernel
private theorem hosts5988 : run (FastHost.check) 5988 4 = true := by decide +kernel
private theorem hosts5992 : run (FastHost.check) 5992 4 = true := by decide +kernel
private theorem hosts5996 : run (FastHost.check) 5996 4 = true := by decide +kernel
private theorem hosts6000 : run (FastHost.check) 6000 4 = true := by decide +kernel
private theorem hosts6004 : run (FastHost.check) 6004 4 = true := by decide +kernel
private theorem hosts6008 : run (FastHost.check) 6008 4 = true := by decide +kernel
private theorem hosts6012 : run (FastHost.check) 6012 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5984 6016 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5984) (sound hosts5988)) (join (sound hosts5992) (sound hosts5996))) (join (join (sound hosts6000) (sound hosts6004)) (join (sound hosts6008) (sound hosts6012)))) : Span (FastHost.check) 5984 6016) i lo hi
end TuranK4Minus.ClassChecks7.B187
