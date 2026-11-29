import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B48
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3072 : run (StrongHost.check) 3072 4 = true := by decide +kernel
private theorem hosts3076 : run (StrongHost.check) 3076 4 = true := by decide +kernel
private theorem hosts3080 : run (StrongHost.check) 3080 4 = true := by decide +kernel
private theorem hosts3084 : run (StrongHost.check) 3084 4 = true := by decide +kernel
private theorem hosts3088 : run (StrongHost.check) 3088 4 = true := by decide +kernel
private theorem hosts3092 : run (StrongHost.check) 3092 4 = true := by decide +kernel
private theorem hosts3096 : run (StrongHost.check) 3096 4 = true := by decide +kernel
private theorem hosts3100 : run (StrongHost.check) 3100 4 = true := by decide +kernel
private theorem hosts3104 : run (StrongHost.check) 3104 4 = true := by decide +kernel
private theorem hosts3108 : run (StrongHost.check) 3108 4 = true := by decide +kernel
private theorem hosts3112 : run (StrongHost.check) 3112 4 = true := by decide +kernel
private theorem hosts3116 : run (StrongHost.check) 3116 4 = true := by decide +kernel
private theorem hosts3120 : run (StrongHost.check) 3120 4 = true := by decide +kernel
private theorem hosts3124 : run (StrongHost.check) 3124 4 = true := by decide +kernel
private theorem hosts3128 : run (StrongHost.check) 3128 4 = true := by decide +kernel
private theorem hosts3132 : run (StrongHost.check) 3132 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3072 3136 := (join (join (join (join (sound hosts3072) (sound hosts3076)) (join (sound hosts3080) (sound hosts3084))) (join (join (sound hosts3088) (sound hosts3092)) (join (sound hosts3096) (sound hosts3100)))) (join (join (join (sound hosts3104) (sound hosts3108)) (join (sound hosts3112) (sound hosts3116))) (join (join (sound hosts3120) (sound hosts3124)) (join (sound hosts3128) (sound hosts3132)))))
end TuranK4Minus.StrongChecks7.B48
