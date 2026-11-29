import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B102
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6528 : run (StrongHost.check) 6528 4 = true := by decide +kernel
private theorem hosts6532 : run (StrongHost.check) 6532 4 = true := by decide +kernel
private theorem hosts6536 : run (StrongHost.check) 6536 4 = true := by decide +kernel
private theorem hosts6540 : run (StrongHost.check) 6540 4 = true := by decide +kernel
private theorem hosts6544 : run (StrongHost.check) 6544 4 = true := by decide +kernel
private theorem hosts6548 : run (StrongHost.check) 6548 4 = true := by decide +kernel
private theorem hosts6552 : run (StrongHost.check) 6552 4 = true := by decide +kernel
private theorem hosts6556 : run (StrongHost.check) 6556 4 = true := by decide +kernel
private theorem hosts6560 : run (StrongHost.check) 6560 4 = true := by decide +kernel
private theorem hosts6564 : run (StrongHost.check) 6564 4 = true := by decide +kernel
private theorem hosts6568 : run (StrongHost.check) 6568 4 = true := by decide +kernel
private theorem hosts6572 : run (StrongHost.check) 6572 4 = true := by decide +kernel
private theorem hosts6576 : run (StrongHost.check) 6576 4 = true := by decide +kernel
private theorem hosts6580 : run (StrongHost.check) 6580 4 = true := by decide +kernel
private theorem hosts6584 : run (StrongHost.check) 6584 4 = true := by decide +kernel
private theorem hosts6588 : run (StrongHost.check) 6588 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6528 6592 := (join (join (join (join (sound hosts6528) (sound hosts6532)) (join (sound hosts6536) (sound hosts6540))) (join (join (sound hosts6544) (sound hosts6548)) (join (sound hosts6552) (sound hosts6556)))) (join (join (join (sound hosts6560) (sound hosts6564)) (join (sound hosts6568) (sound hosts6572))) (join (join (sound hosts6576) (sound hosts6580)) (join (sound hosts6584) (sound hosts6588)))))
end TuranK4Minus.StrongChecks7.B102
