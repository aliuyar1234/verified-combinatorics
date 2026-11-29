import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B55
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3520 : run (StrongHost.check) 3520 4 = true := by decide +kernel
private theorem hosts3524 : run (StrongHost.check) 3524 4 = true := by decide +kernel
private theorem hosts3528 : run (StrongHost.check) 3528 4 = true := by decide +kernel
private theorem hosts3532 : run (StrongHost.check) 3532 4 = true := by decide +kernel
private theorem hosts3536 : run (StrongHost.check) 3536 4 = true := by decide +kernel
private theorem hosts3540 : run (StrongHost.check) 3540 4 = true := by decide +kernel
private theorem hosts3544 : run (StrongHost.check) 3544 4 = true := by decide +kernel
private theorem hosts3548 : run (StrongHost.check) 3548 4 = true := by decide +kernel
private theorem hosts3552 : run (StrongHost.check) 3552 4 = true := by decide +kernel
private theorem hosts3556 : run (StrongHost.check) 3556 4 = true := by decide +kernel
private theorem hosts3560 : run (StrongHost.check) 3560 4 = true := by decide +kernel
private theorem hosts3564 : run (StrongHost.check) 3564 4 = true := by decide +kernel
private theorem hosts3568 : run (StrongHost.check) 3568 4 = true := by decide +kernel
private theorem hosts3572 : run (StrongHost.check) 3572 4 = true := by decide +kernel
private theorem hosts3576 : run (StrongHost.check) 3576 4 = true := by decide +kernel
private theorem hosts3580 : run (StrongHost.check) 3580 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3520 3584 := (join (join (join (join (sound hosts3520) (sound hosts3524)) (join (sound hosts3528) (sound hosts3532))) (join (join (sound hosts3536) (sound hosts3540)) (join (sound hosts3544) (sound hosts3548)))) (join (join (join (sound hosts3552) (sound hosts3556)) (join (sound hosts3560) (sound hosts3564))) (join (join (sound hosts3568) (sound hosts3572)) (join (sound hosts3576) (sound hosts3580)))))
end TuranK4Minus.StrongChecks7.B55
