import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B113
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7232 : run (StrongHost.check) 7232 4 = true := by decide +kernel
private theorem hosts7236 : run (StrongHost.check) 7236 4 = true := by decide +kernel
private theorem hosts7240 : run (StrongHost.check) 7240 4 = true := by decide +kernel
private theorem hosts7244 : run (StrongHost.check) 7244 4 = true := by decide +kernel
private theorem hosts7248 : run (StrongHost.check) 7248 4 = true := by decide +kernel
private theorem hosts7252 : run (StrongHost.check) 7252 4 = true := by decide +kernel
private theorem hosts7256 : run (StrongHost.check) 7256 4 = true := by decide +kernel
private theorem hosts7260 : run (StrongHost.check) 7260 4 = true := by decide +kernel
private theorem hosts7264 : run (StrongHost.check) 7264 4 = true := by decide +kernel
private theorem hosts7268 : run (StrongHost.check) 7268 4 = true := by decide +kernel
private theorem hosts7272 : run (StrongHost.check) 7272 4 = true := by decide +kernel
private theorem hosts7276 : run (StrongHost.check) 7276 4 = true := by decide +kernel
private theorem hosts7280 : run (StrongHost.check) 7280 4 = true := by decide +kernel
private theorem hosts7284 : run (StrongHost.check) 7284 4 = true := by decide +kernel
private theorem hosts7288 : run (StrongHost.check) 7288 4 = true := by decide +kernel
private theorem hosts7292 : run (StrongHost.check) 7292 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7232 7296 := (join (join (join (join (sound hosts7232) (sound hosts7236)) (join (sound hosts7240) (sound hosts7244))) (join (join (sound hosts7248) (sound hosts7252)) (join (sound hosts7256) (sound hosts7260)))) (join (join (join (sound hosts7264) (sound hosts7268)) (join (sound hosts7272) (sound hosts7276))) (join (join (sound hosts7280) (sound hosts7284)) (join (sound hosts7288) (sound hosts7292)))))
end TuranK4Minus.StrongChecks7.B113
