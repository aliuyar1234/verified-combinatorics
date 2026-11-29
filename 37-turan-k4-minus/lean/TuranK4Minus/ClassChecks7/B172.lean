import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B172
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5504 : run (FastHost.check) 5504 4 = true := by decide +kernel
private theorem hosts5508 : run (FastHost.check) 5508 4 = true := by decide +kernel
private theorem hosts5512 : run (FastHost.check) 5512 4 = true := by decide +kernel
private theorem hosts5516 : run (FastHost.check) 5516 4 = true := by decide +kernel
private theorem hosts5520 : run (FastHost.check) 5520 4 = true := by decide +kernel
private theorem hosts5524 : run (FastHost.check) 5524 4 = true := by decide +kernel
private theorem hosts5528 : run (FastHost.check) 5528 4 = true := by decide +kernel
private theorem hosts5532 : run (FastHost.check) 5532 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5504 5536 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5504) (sound hosts5508)) (join (sound hosts5512) (sound hosts5516))) (join (join (sound hosts5520) (sound hosts5524)) (join (sound hosts5528) (sound hosts5532)))) : Span (FastHost.check) 5504 5536) i lo hi
end TuranK4Minus.ClassChecks7.B172
