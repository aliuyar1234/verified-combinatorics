import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B83
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5312 : run (StrongHost.check) 5312 4 = true := by decide +kernel
private theorem hosts5316 : run (StrongHost.check) 5316 4 = true := by decide +kernel
private theorem hosts5320 : run (StrongHost.check) 5320 4 = true := by decide +kernel
private theorem hosts5324 : run (StrongHost.check) 5324 4 = true := by decide +kernel
private theorem hosts5328 : run (StrongHost.check) 5328 4 = true := by decide +kernel
private theorem hosts5332 : run (StrongHost.check) 5332 4 = true := by decide +kernel
private theorem hosts5336 : run (StrongHost.check) 5336 4 = true := by decide +kernel
private theorem hosts5340 : run (StrongHost.check) 5340 4 = true := by decide +kernel
private theorem hosts5344 : run (StrongHost.check) 5344 4 = true := by decide +kernel
private theorem hosts5348 : run (StrongHost.check) 5348 4 = true := by decide +kernel
private theorem hosts5352 : run (StrongHost.check) 5352 4 = true := by decide +kernel
private theorem hosts5356 : run (StrongHost.check) 5356 4 = true := by decide +kernel
private theorem hosts5360 : run (StrongHost.check) 5360 4 = true := by decide +kernel
private theorem hosts5364 : run (StrongHost.check) 5364 4 = true := by decide +kernel
private theorem hosts5368 : run (StrongHost.check) 5368 4 = true := by decide +kernel
private theorem hosts5372 : run (StrongHost.check) 5372 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5312 5376 := (join (join (join (join (sound hosts5312) (sound hosts5316)) (join (sound hosts5320) (sound hosts5324))) (join (join (sound hosts5328) (sound hosts5332)) (join (sound hosts5336) (sound hosts5340)))) (join (join (join (sound hosts5344) (sound hosts5348)) (join (sound hosts5352) (sound hosts5356))) (join (join (sound hosts5360) (sound hosts5364)) (join (sound hosts5368) (sound hosts5372)))))
end TuranK4Minus.StrongChecks7.B83
