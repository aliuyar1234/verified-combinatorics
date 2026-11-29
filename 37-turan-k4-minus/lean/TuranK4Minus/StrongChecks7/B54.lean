import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B54
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3456 : run (StrongHost.check) 3456 4 = true := by decide +kernel
private theorem hosts3460 : run (StrongHost.check) 3460 4 = true := by decide +kernel
private theorem hosts3464 : run (StrongHost.check) 3464 4 = true := by decide +kernel
private theorem hosts3468 : run (StrongHost.check) 3468 4 = true := by decide +kernel
private theorem hosts3472 : run (StrongHost.check) 3472 4 = true := by decide +kernel
private theorem hosts3476 : run (StrongHost.check) 3476 4 = true := by decide +kernel
private theorem hosts3480 : run (StrongHost.check) 3480 4 = true := by decide +kernel
private theorem hosts3484 : run (StrongHost.check) 3484 4 = true := by decide +kernel
private theorem hosts3488 : run (StrongHost.check) 3488 4 = true := by decide +kernel
private theorem hosts3492 : run (StrongHost.check) 3492 4 = true := by decide +kernel
private theorem hosts3496 : run (StrongHost.check) 3496 4 = true := by decide +kernel
private theorem hosts3500 : run (StrongHost.check) 3500 4 = true := by decide +kernel
private theorem hosts3504 : run (StrongHost.check) 3504 4 = true := by decide +kernel
private theorem hosts3508 : run (StrongHost.check) 3508 4 = true := by decide +kernel
private theorem hosts3512 : run (StrongHost.check) 3512 4 = true := by decide +kernel
private theorem hosts3516 : run (StrongHost.check) 3516 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3456 3520 := (join (join (join (join (sound hosts3456) (sound hosts3460)) (join (sound hosts3464) (sound hosts3468))) (join (join (sound hosts3472) (sound hosts3476)) (join (sound hosts3480) (sound hosts3484)))) (join (join (join (sound hosts3488) (sound hosts3492)) (join (sound hosts3496) (sound hosts3500))) (join (join (sound hosts3504) (sound hosts3508)) (join (sound hosts3512) (sound hosts3516)))))
end TuranK4Minus.StrongChecks7.B54
