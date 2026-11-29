import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B41
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2624 : run (StrongHost.check) 2624 4 = true := by decide +kernel
private theorem hosts2628 : run (StrongHost.check) 2628 4 = true := by decide +kernel
private theorem hosts2632 : run (StrongHost.check) 2632 4 = true := by decide +kernel
private theorem hosts2636 : run (StrongHost.check) 2636 4 = true := by decide +kernel
private theorem hosts2640 : run (StrongHost.check) 2640 4 = true := by decide +kernel
private theorem hosts2644 : run (StrongHost.check) 2644 4 = true := by decide +kernel
private theorem hosts2648 : run (StrongHost.check) 2648 4 = true := by decide +kernel
private theorem hosts2652 : run (StrongHost.check) 2652 4 = true := by decide +kernel
private theorem hosts2656 : run (StrongHost.check) 2656 4 = true := by decide +kernel
private theorem hosts2660 : run (StrongHost.check) 2660 4 = true := by decide +kernel
private theorem hosts2664 : run (StrongHost.check) 2664 4 = true := by decide +kernel
private theorem hosts2668 : run (StrongHost.check) 2668 4 = true := by decide +kernel
private theorem hosts2672 : run (StrongHost.check) 2672 4 = true := by decide +kernel
private theorem hosts2676 : run (StrongHost.check) 2676 4 = true := by decide +kernel
private theorem hosts2680 : run (StrongHost.check) 2680 4 = true := by decide +kernel
private theorem hosts2684 : run (StrongHost.check) 2684 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2624 2688 := (join (join (join (join (sound hosts2624) (sound hosts2628)) (join (sound hosts2632) (sound hosts2636))) (join (join (sound hosts2640) (sound hosts2644)) (join (sound hosts2648) (sound hosts2652)))) (join (join (join (sound hosts2656) (sound hosts2660)) (join (sound hosts2664) (sound hosts2668))) (join (join (sound hosts2672) (sound hosts2676)) (join (sound hosts2680) (sound hosts2684)))))
end TuranK4Minus.StrongChecks7.B41
