import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B142
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4544 : run (FastHost.check) 4544 4 = true := by decide +kernel
private theorem hosts4548 : run (FastHost.check) 4548 4 = true := by decide +kernel
private theorem hosts4552 : run (FastHost.check) 4552 4 = true := by decide +kernel
private theorem hosts4556 : run (FastHost.check) 4556 4 = true := by decide +kernel
private theorem hosts4560 : run (FastHost.check) 4560 4 = true := by decide +kernel
private theorem hosts4564 : run (FastHost.check) 4564 4 = true := by decide +kernel
private theorem hosts4568 : run (FastHost.check) 4568 4 = true := by decide +kernel
private theorem hosts4572 : run (FastHost.check) 4572 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4544 4576 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4544) (sound hosts4548)) (join (sound hosts4552) (sound hosts4556))) (join (join (sound hosts4560) (sound hosts4564)) (join (sound hosts4568) (sound hosts4572)))) : Span (FastHost.check) 4544 4576) i lo hi
end TuranK4Minus.ClassChecks7.B142
