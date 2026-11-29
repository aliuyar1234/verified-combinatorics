import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B38
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2432 : run (StrongHost.check) 2432 4 = true := by decide +kernel
private theorem hosts2436 : run (StrongHost.check) 2436 4 = true := by decide +kernel
private theorem hosts2440 : run (StrongHost.check) 2440 4 = true := by decide +kernel
private theorem hosts2444 : run (StrongHost.check) 2444 4 = true := by decide +kernel
private theorem hosts2448 : run (StrongHost.check) 2448 4 = true := by decide +kernel
private theorem hosts2452 : run (StrongHost.check) 2452 4 = true := by decide +kernel
private theorem hosts2456 : run (StrongHost.check) 2456 4 = true := by decide +kernel
private theorem hosts2460 : run (StrongHost.check) 2460 4 = true := by decide +kernel
private theorem hosts2464 : run (StrongHost.check) 2464 4 = true := by decide +kernel
private theorem hosts2468 : run (StrongHost.check) 2468 4 = true := by decide +kernel
private theorem hosts2472 : run (StrongHost.check) 2472 4 = true := by decide +kernel
private theorem hosts2476 : run (StrongHost.check) 2476 4 = true := by decide +kernel
private theorem hosts2480 : run (StrongHost.check) 2480 4 = true := by decide +kernel
private theorem hosts2484 : run (StrongHost.check) 2484 4 = true := by decide +kernel
private theorem hosts2488 : run (StrongHost.check) 2488 4 = true := by decide +kernel
private theorem hosts2492 : run (StrongHost.check) 2492 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2432 2496 := (join (join (join (join (sound hosts2432) (sound hosts2436)) (join (sound hosts2440) (sound hosts2444))) (join (join (sound hosts2448) (sound hosts2452)) (join (sound hosts2456) (sound hosts2460)))) (join (join (join (sound hosts2464) (sound hosts2468)) (join (sound hosts2472) (sound hosts2476))) (join (join (sound hosts2480) (sound hosts2484)) (join (sound hosts2488) (sound hosts2492)))))
end TuranK4Minus.StrongChecks7.B38
