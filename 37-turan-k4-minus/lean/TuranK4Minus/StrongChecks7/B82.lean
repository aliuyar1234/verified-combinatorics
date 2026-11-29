import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B82
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5248 : run (StrongHost.check) 5248 4 = true := by decide +kernel
private theorem hosts5252 : run (StrongHost.check) 5252 4 = true := by decide +kernel
private theorem hosts5256 : run (StrongHost.check) 5256 4 = true := by decide +kernel
private theorem hosts5260 : run (StrongHost.check) 5260 4 = true := by decide +kernel
private theorem hosts5264 : run (StrongHost.check) 5264 4 = true := by decide +kernel
private theorem hosts5268 : run (StrongHost.check) 5268 4 = true := by decide +kernel
private theorem hosts5272 : run (StrongHost.check) 5272 4 = true := by decide +kernel
private theorem hosts5276 : run (StrongHost.check) 5276 4 = true := by decide +kernel
private theorem hosts5280 : run (StrongHost.check) 5280 4 = true := by decide +kernel
private theorem hosts5284 : run (StrongHost.check) 5284 4 = true := by decide +kernel
private theorem hosts5288 : run (StrongHost.check) 5288 4 = true := by decide +kernel
private theorem hosts5292 : run (StrongHost.check) 5292 4 = true := by decide +kernel
private theorem hosts5296 : run (StrongHost.check) 5296 4 = true := by decide +kernel
private theorem hosts5300 : run (StrongHost.check) 5300 4 = true := by decide +kernel
private theorem hosts5304 : run (StrongHost.check) 5304 4 = true := by decide +kernel
private theorem hosts5308 : run (StrongHost.check) 5308 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5248 5312 := (join (join (join (join (sound hosts5248) (sound hosts5252)) (join (sound hosts5256) (sound hosts5260))) (join (join (sound hosts5264) (sound hosts5268)) (join (sound hosts5272) (sound hosts5276)))) (join (join (join (sound hosts5280) (sound hosts5284)) (join (sound hosts5288) (sound hosts5292))) (join (join (sound hosts5296) (sound hosts5300)) (join (sound hosts5304) (sound hosts5308)))))
end TuranK4Minus.StrongChecks7.B82
