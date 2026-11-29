import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B85
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5440 : run (StrongHost.check) 5440 4 = true := by decide +kernel
private theorem hosts5444 : run (StrongHost.check) 5444 4 = true := by decide +kernel
private theorem hosts5448 : run (StrongHost.check) 5448 4 = true := by decide +kernel
private theorem hosts5452 : run (StrongHost.check) 5452 4 = true := by decide +kernel
private theorem hosts5456 : run (StrongHost.check) 5456 4 = true := by decide +kernel
private theorem hosts5460 : run (StrongHost.check) 5460 4 = true := by decide +kernel
private theorem hosts5464 : run (StrongHost.check) 5464 4 = true := by decide +kernel
private theorem hosts5468 : run (StrongHost.check) 5468 4 = true := by decide +kernel
private theorem hosts5472 : run (StrongHost.check) 5472 4 = true := by decide +kernel
private theorem hosts5476 : run (StrongHost.check) 5476 4 = true := by decide +kernel
private theorem hosts5480 : run (StrongHost.check) 5480 4 = true := by decide +kernel
private theorem hosts5484 : run (StrongHost.check) 5484 4 = true := by decide +kernel
private theorem hosts5488 : run (StrongHost.check) 5488 4 = true := by decide +kernel
private theorem hosts5492 : run (StrongHost.check) 5492 4 = true := by decide +kernel
private theorem hosts5496 : run (StrongHost.check) 5496 4 = true := by decide +kernel
private theorem hosts5500 : run (StrongHost.check) 5500 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5440 5504 := (join (join (join (join (sound hosts5440) (sound hosts5444)) (join (sound hosts5448) (sound hosts5452))) (join (join (sound hosts5456) (sound hosts5460)) (join (sound hosts5464) (sound hosts5468)))) (join (join (join (sound hosts5472) (sound hosts5476)) (join (sound hosts5480) (sound hosts5484))) (join (join (sound hosts5488) (sound hosts5492)) (join (sound hosts5496) (sound hosts5500)))))
end TuranK4Minus.StrongChecks7.B85
