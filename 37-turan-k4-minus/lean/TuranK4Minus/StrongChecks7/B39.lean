import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B39
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2496 : run (StrongHost.check) 2496 4 = true := by decide +kernel
private theorem hosts2500 : run (StrongHost.check) 2500 4 = true := by decide +kernel
private theorem hosts2504 : run (StrongHost.check) 2504 4 = true := by decide +kernel
private theorem hosts2508 : run (StrongHost.check) 2508 4 = true := by decide +kernel
private theorem hosts2512 : run (StrongHost.check) 2512 4 = true := by decide +kernel
private theorem hosts2516 : run (StrongHost.check) 2516 4 = true := by decide +kernel
private theorem hosts2520 : run (StrongHost.check) 2520 4 = true := by decide +kernel
private theorem hosts2524 : run (StrongHost.check) 2524 4 = true := by decide +kernel
private theorem hosts2528 : run (StrongHost.check) 2528 4 = true := by decide +kernel
private theorem hosts2532 : run (StrongHost.check) 2532 4 = true := by decide +kernel
private theorem hosts2536 : run (StrongHost.check) 2536 4 = true := by decide +kernel
private theorem hosts2540 : run (StrongHost.check) 2540 4 = true := by decide +kernel
private theorem hosts2544 : run (StrongHost.check) 2544 4 = true := by decide +kernel
private theorem hosts2548 : run (StrongHost.check) 2548 4 = true := by decide +kernel
private theorem hosts2552 : run (StrongHost.check) 2552 4 = true := by decide +kernel
private theorem hosts2556 : run (StrongHost.check) 2556 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2496 2560 := (join (join (join (join (sound hosts2496) (sound hosts2500)) (join (sound hosts2504) (sound hosts2508))) (join (join (sound hosts2512) (sound hosts2516)) (join (sound hosts2520) (sound hosts2524)))) (join (join (join (sound hosts2528) (sound hosts2532)) (join (sound hosts2536) (sound hosts2540))) (join (join (sound hosts2544) (sound hosts2548)) (join (sound hosts2552) (sound hosts2556)))))
end TuranK4Minus.StrongChecks7.B39
