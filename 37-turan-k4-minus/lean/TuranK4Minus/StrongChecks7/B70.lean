import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B70
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4480 : run (StrongHost.check) 4480 4 = true := by decide +kernel
private theorem hosts4484 : run (StrongHost.check) 4484 4 = true := by decide +kernel
private theorem hosts4488 : run (StrongHost.check) 4488 4 = true := by decide +kernel
private theorem hosts4492 : run (StrongHost.check) 4492 4 = true := by decide +kernel
private theorem hosts4496 : run (StrongHost.check) 4496 4 = true := by decide +kernel
private theorem hosts4500 : run (StrongHost.check) 4500 4 = true := by decide +kernel
private theorem hosts4504 : run (StrongHost.check) 4504 4 = true := by decide +kernel
private theorem hosts4508 : run (StrongHost.check) 4508 4 = true := by decide +kernel
private theorem hosts4512 : run (StrongHost.check) 4512 4 = true := by decide +kernel
private theorem hosts4516 : run (StrongHost.check) 4516 4 = true := by decide +kernel
private theorem hosts4520 : run (StrongHost.check) 4520 4 = true := by decide +kernel
private theorem hosts4524 : run (StrongHost.check) 4524 4 = true := by decide +kernel
private theorem hosts4528 : run (StrongHost.check) 4528 4 = true := by decide +kernel
private theorem hosts4532 : run (StrongHost.check) 4532 4 = true := by decide +kernel
private theorem hosts4536 : run (StrongHost.check) 4536 4 = true := by decide +kernel
private theorem hosts4540 : run (StrongHost.check) 4540 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4480 4544 := (join (join (join (join (sound hosts4480) (sound hosts4484)) (join (sound hosts4488) (sound hosts4492))) (join (join (sound hosts4496) (sound hosts4500)) (join (sound hosts4504) (sound hosts4508)))) (join (join (join (sound hosts4512) (sound hosts4516)) (join (sound hosts4520) (sound hosts4524))) (join (join (sound hosts4528) (sound hosts4532)) (join (sound hosts4536) (sound hosts4540)))))
end TuranK4Minus.StrongChecks7.B70
