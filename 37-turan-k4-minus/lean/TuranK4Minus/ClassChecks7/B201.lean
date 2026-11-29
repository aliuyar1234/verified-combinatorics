import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B201
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6432 : run (FastHost.check) 6432 4 = true := by decide +kernel
private theorem hosts6436 : run (FastHost.check) 6436 4 = true := by decide +kernel
private theorem hosts6440 : run (FastHost.check) 6440 4 = true := by decide +kernel
private theorem hosts6444 : run (FastHost.check) 6444 4 = true := by decide +kernel
private theorem hosts6448 : run (FastHost.check) 6448 4 = true := by decide +kernel
private theorem hosts6452 : run (FastHost.check) 6452 4 = true := by decide +kernel
private theorem hosts6456 : run (FastHost.check) 6456 4 = true := by decide +kernel
private theorem hosts6460 : run (FastHost.check) 6460 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6432 6464 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6432) (sound hosts6436)) (join (sound hosts6440) (sound hosts6444))) (join (join (sound hosts6448) (sound hosts6452)) (join (sound hosts6456) (sound hosts6460)))) : Span (FastHost.check) 6432 6464) i lo hi
end TuranK4Minus.ClassChecks7.B201
