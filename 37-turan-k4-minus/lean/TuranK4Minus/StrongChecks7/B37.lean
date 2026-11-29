import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B37
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2368 : run (StrongHost.check) 2368 4 = true := by decide +kernel
private theorem hosts2372 : run (StrongHost.check) 2372 4 = true := by decide +kernel
private theorem hosts2376 : run (StrongHost.check) 2376 4 = true := by decide +kernel
private theorem hosts2380 : run (StrongHost.check) 2380 4 = true := by decide +kernel
private theorem hosts2384 : run (StrongHost.check) 2384 4 = true := by decide +kernel
private theorem hosts2388 : run (StrongHost.check) 2388 4 = true := by decide +kernel
private theorem hosts2392 : run (StrongHost.check) 2392 4 = true := by decide +kernel
private theorem hosts2396 : run (StrongHost.check) 2396 4 = true := by decide +kernel
private theorem hosts2400 : run (StrongHost.check) 2400 4 = true := by decide +kernel
private theorem hosts2404 : run (StrongHost.check) 2404 4 = true := by decide +kernel
private theorem hosts2408 : run (StrongHost.check) 2408 4 = true := by decide +kernel
private theorem hosts2412 : run (StrongHost.check) 2412 4 = true := by decide +kernel
private theorem hosts2416 : run (StrongHost.check) 2416 4 = true := by decide +kernel
private theorem hosts2420 : run (StrongHost.check) 2420 4 = true := by decide +kernel
private theorem hosts2424 : run (StrongHost.check) 2424 4 = true := by decide +kernel
private theorem hosts2428 : run (StrongHost.check) 2428 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2368 2432 := (join (join (join (join (sound hosts2368) (sound hosts2372)) (join (sound hosts2376) (sound hosts2380))) (join (join (sound hosts2384) (sound hosts2388)) (join (sound hosts2392) (sound hosts2396)))) (join (join (join (sound hosts2400) (sound hosts2404)) (join (sound hosts2408) (sound hosts2412))) (join (join (sound hosts2416) (sound hosts2420)) (join (sound hosts2424) (sound hosts2428)))))
end TuranK4Minus.StrongChecks7.B37
