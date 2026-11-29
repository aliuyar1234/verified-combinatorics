import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B71
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4544 : run (StrongHost.check) 4544 4 = true := by decide +kernel
private theorem hosts4548 : run (StrongHost.check) 4548 4 = true := by decide +kernel
private theorem hosts4552 : run (StrongHost.check) 4552 4 = true := by decide +kernel
private theorem hosts4556 : run (StrongHost.check) 4556 4 = true := by decide +kernel
private theorem hosts4560 : run (StrongHost.check) 4560 4 = true := by decide +kernel
private theorem hosts4564 : run (StrongHost.check) 4564 4 = true := by decide +kernel
private theorem hosts4568 : run (StrongHost.check) 4568 4 = true := by decide +kernel
private theorem hosts4572 : run (StrongHost.check) 4572 4 = true := by decide +kernel
private theorem hosts4576 : run (StrongHost.check) 4576 4 = true := by decide +kernel
private theorem hosts4580 : run (StrongHost.check) 4580 4 = true := by decide +kernel
private theorem hosts4584 : run (StrongHost.check) 4584 4 = true := by decide +kernel
private theorem hosts4588 : run (StrongHost.check) 4588 4 = true := by decide +kernel
private theorem hosts4592 : run (StrongHost.check) 4592 4 = true := by decide +kernel
private theorem hosts4596 : run (StrongHost.check) 4596 4 = true := by decide +kernel
private theorem hosts4600 : run (StrongHost.check) 4600 4 = true := by decide +kernel
private theorem hosts4604 : run (StrongHost.check) 4604 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4544 4608 := (join (join (join (join (sound hosts4544) (sound hosts4548)) (join (sound hosts4552) (sound hosts4556))) (join (join (sound hosts4560) (sound hosts4564)) (join (sound hosts4568) (sound hosts4572)))) (join (join (join (sound hosts4576) (sound hosts4580)) (join (sound hosts4584) (sound hosts4588))) (join (join (sound hosts4592) (sound hosts4596)) (join (sound hosts4600) (sound hosts4604)))))
end TuranK4Minus.StrongChecks7.B71
