import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B53
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3392 : run (StrongHost.check) 3392 4 = true := by decide +kernel
private theorem hosts3396 : run (StrongHost.check) 3396 4 = true := by decide +kernel
private theorem hosts3400 : run (StrongHost.check) 3400 4 = true := by decide +kernel
private theorem hosts3404 : run (StrongHost.check) 3404 4 = true := by decide +kernel
private theorem hosts3408 : run (StrongHost.check) 3408 4 = true := by decide +kernel
private theorem hosts3412 : run (StrongHost.check) 3412 4 = true := by decide +kernel
private theorem hosts3416 : run (StrongHost.check) 3416 4 = true := by decide +kernel
private theorem hosts3420 : run (StrongHost.check) 3420 4 = true := by decide +kernel
private theorem hosts3424 : run (StrongHost.check) 3424 4 = true := by decide +kernel
private theorem hosts3428 : run (StrongHost.check) 3428 4 = true := by decide +kernel
private theorem hosts3432 : run (StrongHost.check) 3432 4 = true := by decide +kernel
private theorem hosts3436 : run (StrongHost.check) 3436 4 = true := by decide +kernel
private theorem hosts3440 : run (StrongHost.check) 3440 4 = true := by decide +kernel
private theorem hosts3444 : run (StrongHost.check) 3444 4 = true := by decide +kernel
private theorem hosts3448 : run (StrongHost.check) 3448 4 = true := by decide +kernel
private theorem hosts3452 : run (StrongHost.check) 3452 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3392 3456 := (join (join (join (join (sound hosts3392) (sound hosts3396)) (join (sound hosts3400) (sound hosts3404))) (join (join (sound hosts3408) (sound hosts3412)) (join (sound hosts3416) (sound hosts3420)))) (join (join (join (sound hosts3424) (sound hosts3428)) (join (sound hosts3432) (sound hosts3436))) (join (join (sound hosts3440) (sound hosts3444)) (join (sound hosts3448) (sound hosts3452)))))
end TuranK4Minus.StrongChecks7.B53
