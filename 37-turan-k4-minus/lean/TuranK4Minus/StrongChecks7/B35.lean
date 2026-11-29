import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B35
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2240 : run (StrongHost.check) 2240 4 = true := by decide +kernel
private theorem hosts2244 : run (StrongHost.check) 2244 4 = true := by decide +kernel
private theorem hosts2248 : run (StrongHost.check) 2248 4 = true := by decide +kernel
private theorem hosts2252 : run (StrongHost.check) 2252 4 = true := by decide +kernel
private theorem hosts2256 : run (StrongHost.check) 2256 4 = true := by decide +kernel
private theorem hosts2260 : run (StrongHost.check) 2260 4 = true := by decide +kernel
private theorem hosts2264 : run (StrongHost.check) 2264 4 = true := by decide +kernel
private theorem hosts2268 : run (StrongHost.check) 2268 4 = true := by decide +kernel
private theorem hosts2272 : run (StrongHost.check) 2272 4 = true := by decide +kernel
private theorem hosts2276 : run (StrongHost.check) 2276 4 = true := by decide +kernel
private theorem hosts2280 : run (StrongHost.check) 2280 4 = true := by decide +kernel
private theorem hosts2284 : run (StrongHost.check) 2284 4 = true := by decide +kernel
private theorem hosts2288 : run (StrongHost.check) 2288 4 = true := by decide +kernel
private theorem hosts2292 : run (StrongHost.check) 2292 4 = true := by decide +kernel
private theorem hosts2296 : run (StrongHost.check) 2296 4 = true := by decide +kernel
private theorem hosts2300 : run (StrongHost.check) 2300 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2240 2304 := (join (join (join (join (sound hosts2240) (sound hosts2244)) (join (sound hosts2248) (sound hosts2252))) (join (join (sound hosts2256) (sound hosts2260)) (join (sound hosts2264) (sound hosts2268)))) (join (join (join (sound hosts2272) (sound hosts2276)) (join (sound hosts2280) (sound hosts2284))) (join (join (sound hosts2288) (sound hosts2292)) (join (sound hosts2296) (sound hosts2300)))))
end TuranK4Minus.StrongChecks7.B35
