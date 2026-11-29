import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B117
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7488 : run (StrongHost.check) 7488 4 = true := by decide +kernel
private theorem hosts7492 : run (StrongHost.check) 7492 4 = true := by decide +kernel
private theorem hosts7496 : run (StrongHost.check) 7496 4 = true := by decide +kernel
private theorem hosts7500 : run (StrongHost.check) 7500 4 = true := by decide +kernel
private theorem hosts7504 : run (StrongHost.check) 7504 4 = true := by decide +kernel
private theorem hosts7508 : run (StrongHost.check) 7508 4 = true := by decide +kernel
private theorem hosts7512 : run (StrongHost.check) 7512 4 = true := by decide +kernel
private theorem hosts7516 : run (StrongHost.check) 7516 4 = true := by decide +kernel
private theorem hosts7520 : run (StrongHost.check) 7520 4 = true := by decide +kernel
private theorem hosts7524 : run (StrongHost.check) 7524 4 = true := by decide +kernel
private theorem hosts7528 : run (StrongHost.check) 7528 4 = true := by decide +kernel
private theorem hosts7532 : run (StrongHost.check) 7532 4 = true := by decide +kernel
private theorem hosts7536 : run (StrongHost.check) 7536 4 = true := by decide +kernel
private theorem hosts7540 : run (StrongHost.check) 7540 4 = true := by decide +kernel
private theorem hosts7544 : run (StrongHost.check) 7544 4 = true := by decide +kernel
private theorem hosts7548 : run (StrongHost.check) 7548 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7488 7552 := (join (join (join (join (sound hosts7488) (sound hosts7492)) (join (sound hosts7496) (sound hosts7500))) (join (join (sound hosts7504) (sound hosts7508)) (join (sound hosts7512) (sound hosts7516)))) (join (join (join (sound hosts7520) (sound hosts7524)) (join (sound hosts7528) (sound hosts7532))) (join (join (sound hosts7536) (sound hosts7540)) (join (sound hosts7544) (sound hosts7548)))))
end TuranK4Minus.StrongChecks7.B117
