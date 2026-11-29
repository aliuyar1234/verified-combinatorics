import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B50
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3200 : run (StrongHost.check) 3200 4 = true := by decide +kernel
private theorem hosts3204 : run (StrongHost.check) 3204 4 = true := by decide +kernel
private theorem hosts3208 : run (StrongHost.check) 3208 4 = true := by decide +kernel
private theorem hosts3212 : run (StrongHost.check) 3212 4 = true := by decide +kernel
private theorem hosts3216 : run (StrongHost.check) 3216 4 = true := by decide +kernel
private theorem hosts3220 : run (StrongHost.check) 3220 4 = true := by decide +kernel
private theorem hosts3224 : run (StrongHost.check) 3224 4 = true := by decide +kernel
private theorem hosts3228 : run (StrongHost.check) 3228 4 = true := by decide +kernel
private theorem hosts3232 : run (StrongHost.check) 3232 4 = true := by decide +kernel
private theorem hosts3236 : run (StrongHost.check) 3236 4 = true := by decide +kernel
private theorem hosts3240 : run (StrongHost.check) 3240 4 = true := by decide +kernel
private theorem hosts3244 : run (StrongHost.check) 3244 4 = true := by decide +kernel
private theorem hosts3248 : run (StrongHost.check) 3248 4 = true := by decide +kernel
private theorem hosts3252 : run (StrongHost.check) 3252 4 = true := by decide +kernel
private theorem hosts3256 : run (StrongHost.check) 3256 4 = true := by decide +kernel
private theorem hosts3260 : run (StrongHost.check) 3260 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3200 3264 := (join (join (join (join (sound hosts3200) (sound hosts3204)) (join (sound hosts3208) (sound hosts3212))) (join (join (sound hosts3216) (sound hosts3220)) (join (sound hosts3224) (sound hosts3228)))) (join (join (join (sound hosts3232) (sound hosts3236)) (join (sound hosts3240) (sound hosts3244))) (join (join (sound hosts3248) (sound hosts3252)) (join (sound hosts3256) (sound hosts3260)))))
end TuranK4Minus.StrongChecks7.B50
