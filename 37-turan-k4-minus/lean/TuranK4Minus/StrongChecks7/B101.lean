import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B101
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6464 : run (StrongHost.check) 6464 4 = true := by decide +kernel
private theorem hosts6468 : run (StrongHost.check) 6468 4 = true := by decide +kernel
private theorem hosts6472 : run (StrongHost.check) 6472 4 = true := by decide +kernel
private theorem hosts6476 : run (StrongHost.check) 6476 4 = true := by decide +kernel
private theorem hosts6480 : run (StrongHost.check) 6480 4 = true := by decide +kernel
private theorem hosts6484 : run (StrongHost.check) 6484 4 = true := by decide +kernel
private theorem hosts6488 : run (StrongHost.check) 6488 4 = true := by decide +kernel
private theorem hosts6492 : run (StrongHost.check) 6492 4 = true := by decide +kernel
private theorem hosts6496 : run (StrongHost.check) 6496 4 = true := by decide +kernel
private theorem hosts6500 : run (StrongHost.check) 6500 4 = true := by decide +kernel
private theorem hosts6504 : run (StrongHost.check) 6504 4 = true := by decide +kernel
private theorem hosts6508 : run (StrongHost.check) 6508 4 = true := by decide +kernel
private theorem hosts6512 : run (StrongHost.check) 6512 4 = true := by decide +kernel
private theorem hosts6516 : run (StrongHost.check) 6516 4 = true := by decide +kernel
private theorem hosts6520 : run (StrongHost.check) 6520 4 = true := by decide +kernel
private theorem hosts6524 : run (StrongHost.check) 6524 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6464 6528 := (join (join (join (join (sound hosts6464) (sound hosts6468)) (join (sound hosts6472) (sound hosts6476))) (join (join (sound hosts6480) (sound hosts6484)) (join (sound hosts6488) (sound hosts6492)))) (join (join (join (sound hosts6496) (sound hosts6500)) (join (sound hosts6504) (sound hosts6508))) (join (join (sound hosts6512) (sound hosts6516)) (join (sound hosts6520) (sound hosts6524)))))
end TuranK4Minus.StrongChecks7.B101
