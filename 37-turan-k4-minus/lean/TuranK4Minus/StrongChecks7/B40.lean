import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B40
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2560 : run (StrongHost.check) 2560 4 = true := by decide +kernel
private theorem hosts2564 : run (StrongHost.check) 2564 4 = true := by decide +kernel
private theorem hosts2568 : run (StrongHost.check) 2568 4 = true := by decide +kernel
private theorem hosts2572 : run (StrongHost.check) 2572 4 = true := by decide +kernel
private theorem hosts2576 : run (StrongHost.check) 2576 4 = true := by decide +kernel
private theorem hosts2580 : run (StrongHost.check) 2580 4 = true := by decide +kernel
private theorem hosts2584 : run (StrongHost.check) 2584 4 = true := by decide +kernel
private theorem hosts2588 : run (StrongHost.check) 2588 4 = true := by decide +kernel
private theorem hosts2592 : run (StrongHost.check) 2592 4 = true := by decide +kernel
private theorem hosts2596 : run (StrongHost.check) 2596 4 = true := by decide +kernel
private theorem hosts2600 : run (StrongHost.check) 2600 4 = true := by decide +kernel
private theorem hosts2604 : run (StrongHost.check) 2604 4 = true := by decide +kernel
private theorem hosts2608 : run (StrongHost.check) 2608 4 = true := by decide +kernel
private theorem hosts2612 : run (StrongHost.check) 2612 4 = true := by decide +kernel
private theorem hosts2616 : run (StrongHost.check) 2616 4 = true := by decide +kernel
private theorem hosts2620 : run (StrongHost.check) 2620 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2560 2624 := (join (join (join (join (sound hosts2560) (sound hosts2564)) (join (sound hosts2568) (sound hosts2572))) (join (join (sound hosts2576) (sound hosts2580)) (join (sound hosts2584) (sound hosts2588)))) (join (join (join (sound hosts2592) (sound hosts2596)) (join (sound hosts2600) (sound hosts2604))) (join (join (sound hosts2608) (sound hosts2612)) (join (sound hosts2616) (sound hosts2620)))))
end TuranK4Minus.StrongChecks7.B40
