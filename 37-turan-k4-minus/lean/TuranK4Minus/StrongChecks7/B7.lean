import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B7
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts448 : run (StrongHost.check) 448 4 = true := by decide +kernel
private theorem hosts452 : run (StrongHost.check) 452 4 = true := by decide +kernel
private theorem hosts456 : run (StrongHost.check) 456 4 = true := by decide +kernel
private theorem hosts460 : run (StrongHost.check) 460 4 = true := by decide +kernel
private theorem hosts464 : run (StrongHost.check) 464 4 = true := by decide +kernel
private theorem hosts468 : run (StrongHost.check) 468 4 = true := by decide +kernel
private theorem hosts472 : run (StrongHost.check) 472 4 = true := by decide +kernel
private theorem hosts476 : run (StrongHost.check) 476 4 = true := by decide +kernel
private theorem hosts480 : run (StrongHost.check) 480 4 = true := by decide +kernel
private theorem hosts484 : run (StrongHost.check) 484 4 = true := by decide +kernel
private theorem hosts488 : run (StrongHost.check) 488 4 = true := by decide +kernel
private theorem hosts492 : run (StrongHost.check) 492 4 = true := by decide +kernel
private theorem hosts496 : run (StrongHost.check) 496 4 = true := by decide +kernel
private theorem hosts500 : run (StrongHost.check) 500 4 = true := by decide +kernel
private theorem hosts504 : run (StrongHost.check) 504 4 = true := by decide +kernel
private theorem hosts508 : run (StrongHost.check) 508 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 448 512 := (join (join (join (join (sound hosts448) (sound hosts452)) (join (sound hosts456) (sound hosts460))) (join (join (sound hosts464) (sound hosts468)) (join (sound hosts472) (sound hosts476)))) (join (join (join (sound hosts480) (sound hosts484)) (join (sound hosts488) (sound hosts492))) (join (join (sound hosts496) (sound hosts500)) (join (sound hosts504) (sound hosts508)))))
end TuranK4Minus.StrongChecks7.B7
