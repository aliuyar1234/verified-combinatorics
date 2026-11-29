import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B49
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3136 : run (StrongHost.check) 3136 4 = true := by decide +kernel
private theorem hosts3140 : run (StrongHost.check) 3140 4 = true := by decide +kernel
private theorem hosts3144 : run (StrongHost.check) 3144 4 = true := by decide +kernel
private theorem hosts3148 : run (StrongHost.check) 3148 4 = true := by decide +kernel
private theorem hosts3152 : run (StrongHost.check) 3152 4 = true := by decide +kernel
private theorem hosts3156 : run (StrongHost.check) 3156 4 = true := by decide +kernel
private theorem hosts3160 : run (StrongHost.check) 3160 4 = true := by decide +kernel
private theorem hosts3164 : run (StrongHost.check) 3164 4 = true := by decide +kernel
private theorem hosts3168 : run (StrongHost.check) 3168 4 = true := by decide +kernel
private theorem hosts3172 : run (StrongHost.check) 3172 4 = true := by decide +kernel
private theorem hosts3176 : run (StrongHost.check) 3176 4 = true := by decide +kernel
private theorem hosts3180 : run (StrongHost.check) 3180 4 = true := by decide +kernel
private theorem hosts3184 : run (StrongHost.check) 3184 4 = true := by decide +kernel
private theorem hosts3188 : run (StrongHost.check) 3188 4 = true := by decide +kernel
private theorem hosts3192 : run (StrongHost.check) 3192 4 = true := by decide +kernel
private theorem hosts3196 : run (StrongHost.check) 3196 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3136 3200 := (join (join (join (join (sound hosts3136) (sound hosts3140)) (join (sound hosts3144) (sound hosts3148))) (join (join (sound hosts3152) (sound hosts3156)) (join (sound hosts3160) (sound hosts3164)))) (join (join (join (sound hosts3168) (sound hosts3172)) (join (sound hosts3176) (sound hosts3180))) (join (join (sound hosts3184) (sound hosts3188)) (join (sound hosts3192) (sound hosts3196)))))
end TuranK4Minus.StrongChecks7.B49
