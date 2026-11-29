import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B118
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7552 : run (StrongHost.check) 7552 4 = true := by decide +kernel
private theorem hosts7556 : run (StrongHost.check) 7556 4 = true := by decide +kernel
private theorem hosts7560 : run (StrongHost.check) 7560 4 = true := by decide +kernel
private theorem hosts7564 : run (StrongHost.check) 7564 4 = true := by decide +kernel
private theorem hosts7568 : run (StrongHost.check) 7568 4 = true := by decide +kernel
private theorem hosts7572 : run (StrongHost.check) 7572 4 = true := by decide +kernel
private theorem hosts7576 : run (StrongHost.check) 7576 4 = true := by decide +kernel
private theorem hosts7580 : run (StrongHost.check) 7580 4 = true := by decide +kernel
private theorem hosts7584 : run (StrongHost.check) 7584 4 = true := by decide +kernel
private theorem hosts7588 : run (StrongHost.check) 7588 4 = true := by decide +kernel
private theorem hosts7592 : run (StrongHost.check) 7592 4 = true := by decide +kernel
private theorem hosts7596 : run (StrongHost.check) 7596 4 = true := by decide +kernel
private theorem hosts7600 : run (StrongHost.check) 7600 4 = true := by decide +kernel
private theorem hosts7604 : run (StrongHost.check) 7604 4 = true := by decide +kernel
private theorem hosts7608 : run (StrongHost.check) 7608 4 = true := by decide +kernel
private theorem hosts7612 : run (StrongHost.check) 7612 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7552 7616 := (join (join (join (join (sound hosts7552) (sound hosts7556)) (join (sound hosts7560) (sound hosts7564))) (join (join (sound hosts7568) (sound hosts7572)) (join (sound hosts7576) (sound hosts7580)))) (join (join (join (sound hosts7584) (sound hosts7588)) (join (sound hosts7592) (sound hosts7596))) (join (join (sound hosts7600) (sound hosts7604)) (join (sound hosts7608) (sound hosts7612)))))
end TuranK4Minus.StrongChecks7.B118
