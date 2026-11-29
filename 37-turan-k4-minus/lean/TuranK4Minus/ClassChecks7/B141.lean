import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B141
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4512 : run (FastHost.check) 4512 4 = true := by decide +kernel
private theorem hosts4516 : run (FastHost.check) 4516 4 = true := by decide +kernel
private theorem hosts4520 : run (FastHost.check) 4520 4 = true := by decide +kernel
private theorem hosts4524 : run (FastHost.check) 4524 4 = true := by decide +kernel
private theorem hosts4528 : run (FastHost.check) 4528 4 = true := by decide +kernel
private theorem hosts4532 : run (FastHost.check) 4532 4 = true := by decide +kernel
private theorem hosts4536 : run (FastHost.check) 4536 4 = true := by decide +kernel
private theorem hosts4540 : run (FastHost.check) 4540 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4512 4544 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4512) (sound hosts4516)) (join (sound hosts4520) (sound hosts4524))) (join (join (sound hosts4528) (sound hosts4532)) (join (sound hosts4536) (sound hosts4540)))) : Span (FastHost.check) 4512 4544) i lo hi
end TuranK4Minus.ClassChecks7.B141
