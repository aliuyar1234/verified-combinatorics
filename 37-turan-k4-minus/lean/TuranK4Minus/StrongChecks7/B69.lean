import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B69
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4416 : run (StrongHost.check) 4416 4 = true := by decide +kernel
private theorem hosts4420 : run (StrongHost.check) 4420 4 = true := by decide +kernel
private theorem hosts4424 : run (StrongHost.check) 4424 4 = true := by decide +kernel
private theorem hosts4428 : run (StrongHost.check) 4428 4 = true := by decide +kernel
private theorem hosts4432 : run (StrongHost.check) 4432 4 = true := by decide +kernel
private theorem hosts4436 : run (StrongHost.check) 4436 4 = true := by decide +kernel
private theorem hosts4440 : run (StrongHost.check) 4440 4 = true := by decide +kernel
private theorem hosts4444 : run (StrongHost.check) 4444 4 = true := by decide +kernel
private theorem hosts4448 : run (StrongHost.check) 4448 4 = true := by decide +kernel
private theorem hosts4452 : run (StrongHost.check) 4452 4 = true := by decide +kernel
private theorem hosts4456 : run (StrongHost.check) 4456 4 = true := by decide +kernel
private theorem hosts4460 : run (StrongHost.check) 4460 4 = true := by decide +kernel
private theorem hosts4464 : run (StrongHost.check) 4464 4 = true := by decide +kernel
private theorem hosts4468 : run (StrongHost.check) 4468 4 = true := by decide +kernel
private theorem hosts4472 : run (StrongHost.check) 4472 4 = true := by decide +kernel
private theorem hosts4476 : run (StrongHost.check) 4476 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4416 4480 := (join (join (join (join (sound hosts4416) (sound hosts4420)) (join (sound hosts4424) (sound hosts4428))) (join (join (sound hosts4432) (sound hosts4436)) (join (sound hosts4440) (sound hosts4444)))) (join (join (join (sound hosts4448) (sound hosts4452)) (join (sound hosts4456) (sound hosts4460))) (join (join (sound hosts4464) (sound hosts4468)) (join (sound hosts4472) (sound hosts4476)))))
end TuranK4Minus.StrongChecks7.B69
