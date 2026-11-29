import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B52
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3328 : run (StrongHost.check) 3328 4 = true := by decide +kernel
private theorem hosts3332 : run (StrongHost.check) 3332 4 = true := by decide +kernel
private theorem hosts3336 : run (StrongHost.check) 3336 4 = true := by decide +kernel
private theorem hosts3340 : run (StrongHost.check) 3340 4 = true := by decide +kernel
private theorem hosts3344 : run (StrongHost.check) 3344 4 = true := by decide +kernel
private theorem hosts3348 : run (StrongHost.check) 3348 4 = true := by decide +kernel
private theorem hosts3352 : run (StrongHost.check) 3352 4 = true := by decide +kernel
private theorem hosts3356 : run (StrongHost.check) 3356 4 = true := by decide +kernel
private theorem hosts3360 : run (StrongHost.check) 3360 4 = true := by decide +kernel
private theorem hosts3364 : run (StrongHost.check) 3364 4 = true := by decide +kernel
private theorem hosts3368 : run (StrongHost.check) 3368 4 = true := by decide +kernel
private theorem hosts3372 : run (StrongHost.check) 3372 4 = true := by decide +kernel
private theorem hosts3376 : run (StrongHost.check) 3376 4 = true := by decide +kernel
private theorem hosts3380 : run (StrongHost.check) 3380 4 = true := by decide +kernel
private theorem hosts3384 : run (StrongHost.check) 3384 4 = true := by decide +kernel
private theorem hosts3388 : run (StrongHost.check) 3388 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3328 3392 := (join (join (join (join (sound hosts3328) (sound hosts3332)) (join (sound hosts3336) (sound hosts3340))) (join (join (sound hosts3344) (sound hosts3348)) (join (sound hosts3352) (sound hosts3356)))) (join (join (join (sound hosts3360) (sound hosts3364)) (join (sound hosts3368) (sound hosts3372))) (join (join (sound hosts3376) (sound hosts3380)) (join (sound hosts3384) (sound hosts3388)))))
end TuranK4Minus.StrongChecks7.B52
