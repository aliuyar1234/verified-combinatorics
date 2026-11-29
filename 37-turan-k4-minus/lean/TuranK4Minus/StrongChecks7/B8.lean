import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B8
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts512 : run (StrongHost.check) 512 4 = true := by decide +kernel
private theorem hosts516 : run (StrongHost.check) 516 4 = true := by decide +kernel
private theorem hosts520 : run (StrongHost.check) 520 4 = true := by decide +kernel
private theorem hosts524 : run (StrongHost.check) 524 4 = true := by decide +kernel
private theorem hosts528 : run (StrongHost.check) 528 4 = true := by decide +kernel
private theorem hosts532 : run (StrongHost.check) 532 4 = true := by decide +kernel
private theorem hosts536 : run (StrongHost.check) 536 4 = true := by decide +kernel
private theorem hosts540 : run (StrongHost.check) 540 4 = true := by decide +kernel
private theorem hosts544 : run (StrongHost.check) 544 4 = true := by decide +kernel
private theorem hosts548 : run (StrongHost.check) 548 4 = true := by decide +kernel
private theorem hosts552 : run (StrongHost.check) 552 4 = true := by decide +kernel
private theorem hosts556 : run (StrongHost.check) 556 4 = true := by decide +kernel
private theorem hosts560 : run (StrongHost.check) 560 4 = true := by decide +kernel
private theorem hosts564 : run (StrongHost.check) 564 4 = true := by decide +kernel
private theorem hosts568 : run (StrongHost.check) 568 4 = true := by decide +kernel
private theorem hosts572 : run (StrongHost.check) 572 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 512 576 := (join (join (join (join (sound hosts512) (sound hosts516)) (join (sound hosts520) (sound hosts524))) (join (join (sound hosts528) (sound hosts532)) (join (sound hosts536) (sound hosts540)))) (join (join (join (sound hosts544) (sound hosts548)) (join (sound hosts552) (sound hosts556))) (join (join (sound hosts560) (sound hosts564)) (join (sound hosts568) (sound hosts572)))))
end TuranK4Minus.StrongChecks7.B8
