import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B86
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5504 : run (StrongHost.check) 5504 4 = true := by decide +kernel
private theorem hosts5508 : run (StrongHost.check) 5508 4 = true := by decide +kernel
private theorem hosts5512 : run (StrongHost.check) 5512 4 = true := by decide +kernel
private theorem hosts5516 : run (StrongHost.check) 5516 4 = true := by decide +kernel
private theorem hosts5520 : run (StrongHost.check) 5520 4 = true := by decide +kernel
private theorem hosts5524 : run (StrongHost.check) 5524 4 = true := by decide +kernel
private theorem hosts5528 : run (StrongHost.check) 5528 4 = true := by decide +kernel
private theorem hosts5532 : run (StrongHost.check) 5532 4 = true := by decide +kernel
private theorem hosts5536 : run (StrongHost.check) 5536 4 = true := by decide +kernel
private theorem hosts5540 : run (StrongHost.check) 5540 4 = true := by decide +kernel
private theorem hosts5544 : run (StrongHost.check) 5544 4 = true := by decide +kernel
private theorem hosts5548 : run (StrongHost.check) 5548 4 = true := by decide +kernel
private theorem hosts5552 : run (StrongHost.check) 5552 4 = true := by decide +kernel
private theorem hosts5556 : run (StrongHost.check) 5556 4 = true := by decide +kernel
private theorem hosts5560 : run (StrongHost.check) 5560 4 = true := by decide +kernel
private theorem hosts5564 : run (StrongHost.check) 5564 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5504 5568 := (join (join (join (join (sound hosts5504) (sound hosts5508)) (join (sound hosts5512) (sound hosts5516))) (join (join (sound hosts5520) (sound hosts5524)) (join (sound hosts5528) (sound hosts5532)))) (join (join (join (sound hosts5536) (sound hosts5540)) (join (sound hosts5544) (sound hosts5548))) (join (join (sound hosts5552) (sound hosts5556)) (join (sound hosts5560) (sound hosts5564)))))
end TuranK4Minus.StrongChecks7.B86
