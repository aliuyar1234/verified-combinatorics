import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B36
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2304 : run (StrongHost.check) 2304 4 = true := by decide +kernel
private theorem hosts2308 : run (StrongHost.check) 2308 4 = true := by decide +kernel
private theorem hosts2312 : run (StrongHost.check) 2312 4 = true := by decide +kernel
private theorem hosts2316 : run (StrongHost.check) 2316 4 = true := by decide +kernel
private theorem hosts2320 : run (StrongHost.check) 2320 4 = true := by decide +kernel
private theorem hosts2324 : run (StrongHost.check) 2324 4 = true := by decide +kernel
private theorem hosts2328 : run (StrongHost.check) 2328 4 = true := by decide +kernel
private theorem hosts2332 : run (StrongHost.check) 2332 4 = true := by decide +kernel
private theorem hosts2336 : run (StrongHost.check) 2336 4 = true := by decide +kernel
private theorem hosts2340 : run (StrongHost.check) 2340 4 = true := by decide +kernel
private theorem hosts2344 : run (StrongHost.check) 2344 4 = true := by decide +kernel
private theorem hosts2348 : run (StrongHost.check) 2348 4 = true := by decide +kernel
private theorem hosts2352 : run (StrongHost.check) 2352 4 = true := by decide +kernel
private theorem hosts2356 : run (StrongHost.check) 2356 4 = true := by decide +kernel
private theorem hosts2360 : run (StrongHost.check) 2360 4 = true := by decide +kernel
private theorem hosts2364 : run (StrongHost.check) 2364 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2304 2368 := (join (join (join (join (sound hosts2304) (sound hosts2308)) (join (sound hosts2312) (sound hosts2316))) (join (join (sound hosts2320) (sound hosts2324)) (join (sound hosts2328) (sound hosts2332)))) (join (join (join (sound hosts2336) (sound hosts2340)) (join (sound hosts2344) (sound hosts2348))) (join (join (sound hosts2352) (sound hosts2356)) (join (sound hosts2360) (sound hosts2364)))))
end TuranK4Minus.StrongChecks7.B36
