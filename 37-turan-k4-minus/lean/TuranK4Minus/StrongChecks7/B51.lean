import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B51
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3264 : run (StrongHost.check) 3264 4 = true := by decide +kernel
private theorem hosts3268 : run (StrongHost.check) 3268 4 = true := by decide +kernel
private theorem hosts3272 : run (StrongHost.check) 3272 4 = true := by decide +kernel
private theorem hosts3276 : run (StrongHost.check) 3276 4 = true := by decide +kernel
private theorem hosts3280 : run (StrongHost.check) 3280 4 = true := by decide +kernel
private theorem hosts3284 : run (StrongHost.check) 3284 4 = true := by decide +kernel
private theorem hosts3288 : run (StrongHost.check) 3288 4 = true := by decide +kernel
private theorem hosts3292 : run (StrongHost.check) 3292 4 = true := by decide +kernel
private theorem hosts3296 : run (StrongHost.check) 3296 4 = true := by decide +kernel
private theorem hosts3300 : run (StrongHost.check) 3300 4 = true := by decide +kernel
private theorem hosts3304 : run (StrongHost.check) 3304 4 = true := by decide +kernel
private theorem hosts3308 : run (StrongHost.check) 3308 4 = true := by decide +kernel
private theorem hosts3312 : run (StrongHost.check) 3312 4 = true := by decide +kernel
private theorem hosts3316 : run (StrongHost.check) 3316 4 = true := by decide +kernel
private theorem hosts3320 : run (StrongHost.check) 3320 4 = true := by decide +kernel
private theorem hosts3324 : run (StrongHost.check) 3324 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3264 3328 := (join (join (join (join (sound hosts3264) (sound hosts3268)) (join (sound hosts3272) (sound hosts3276))) (join (join (sound hosts3280) (sound hosts3284)) (join (sound hosts3288) (sound hosts3292)))) (join (join (join (sound hosts3296) (sound hosts3300)) (join (sound hosts3304) (sound hosts3308))) (join (join (sound hosts3312) (sound hosts3316)) (join (sound hosts3320) (sound hosts3324)))))
end TuranK4Minus.StrongChecks7.B51
