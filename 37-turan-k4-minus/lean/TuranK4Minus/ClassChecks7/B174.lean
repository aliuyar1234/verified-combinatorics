import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B174
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5568 : run (FastHost.check) 5568 4 = true := by decide +kernel
private theorem hosts5572 : run (FastHost.check) 5572 4 = true := by decide +kernel
private theorem hosts5576 : run (FastHost.check) 5576 4 = true := by decide +kernel
private theorem hosts5580 : run (FastHost.check) 5580 4 = true := by decide +kernel
private theorem hosts5584 : run (FastHost.check) 5584 4 = true := by decide +kernel
private theorem hosts5588 : run (FastHost.check) 5588 4 = true := by decide +kernel
private theorem hosts5592 : run (FastHost.check) 5592 4 = true := by decide +kernel
private theorem hosts5596 : run (FastHost.check) 5596 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5568 5600 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5568) (sound hosts5572)) (join (sound hosts5576) (sound hosts5580))) (join (join (sound hosts5584) (sound hosts5588)) (join (sound hosts5592) (sound hosts5596)))) : Span (FastHost.check) 5568 5600) i lo hi
end TuranK4Minus.ClassChecks7.B174
