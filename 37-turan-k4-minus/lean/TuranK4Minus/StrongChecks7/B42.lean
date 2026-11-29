import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B42
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2688 : run (StrongHost.check) 2688 4 = true := by decide +kernel
private theorem hosts2692 : run (StrongHost.check) 2692 4 = true := by decide +kernel
private theorem hosts2696 : run (StrongHost.check) 2696 4 = true := by decide +kernel
private theorem hosts2700 : run (StrongHost.check) 2700 4 = true := by decide +kernel
private theorem hosts2704 : run (StrongHost.check) 2704 4 = true := by decide +kernel
private theorem hosts2708 : run (StrongHost.check) 2708 4 = true := by decide +kernel
private theorem hosts2712 : run (StrongHost.check) 2712 4 = true := by decide +kernel
private theorem hosts2716 : run (StrongHost.check) 2716 4 = true := by decide +kernel
private theorem hosts2720 : run (StrongHost.check) 2720 4 = true := by decide +kernel
private theorem hosts2724 : run (StrongHost.check) 2724 4 = true := by decide +kernel
private theorem hosts2728 : run (StrongHost.check) 2728 4 = true := by decide +kernel
private theorem hosts2732 : run (StrongHost.check) 2732 4 = true := by decide +kernel
private theorem hosts2736 : run (StrongHost.check) 2736 4 = true := by decide +kernel
private theorem hosts2740 : run (StrongHost.check) 2740 4 = true := by decide +kernel
private theorem hosts2744 : run (StrongHost.check) 2744 4 = true := by decide +kernel
private theorem hosts2748 : run (StrongHost.check) 2748 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2688 2752 := (join (join (join (join (sound hosts2688) (sound hosts2692)) (join (sound hosts2696) (sound hosts2700))) (join (join (sound hosts2704) (sound hosts2708)) (join (sound hosts2712) (sound hosts2716)))) (join (join (join (sound hosts2720) (sound hosts2724)) (join (sound hosts2728) (sound hosts2732))) (join (join (sound hosts2736) (sound hosts2740)) (join (sound hosts2744) (sound hosts2748)))))
end TuranK4Minus.StrongChecks7.B42
