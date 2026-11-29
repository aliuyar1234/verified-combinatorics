import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B4
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts256 : run (StrongHost.check) 256 4 = true := by decide +kernel
private theorem hosts260 : run (StrongHost.check) 260 4 = true := by decide +kernel
private theorem hosts264 : run (StrongHost.check) 264 4 = true := by decide +kernel
private theorem hosts268 : run (StrongHost.check) 268 4 = true := by decide +kernel
private theorem hosts272 : run (StrongHost.check) 272 4 = true := by decide +kernel
private theorem hosts276 : run (StrongHost.check) 276 4 = true := by decide +kernel
private theorem hosts280 : run (StrongHost.check) 280 4 = true := by decide +kernel
private theorem hosts284 : run (StrongHost.check) 284 4 = true := by decide +kernel
private theorem hosts288 : run (StrongHost.check) 288 4 = true := by decide +kernel
private theorem hosts292 : run (StrongHost.check) 292 4 = true := by decide +kernel
private theorem hosts296 : run (StrongHost.check) 296 4 = true := by decide +kernel
private theorem hosts300 : run (StrongHost.check) 300 4 = true := by decide +kernel
private theorem hosts304 : run (StrongHost.check) 304 4 = true := by decide +kernel
private theorem hosts308 : run (StrongHost.check) 308 4 = true := by decide +kernel
private theorem hosts312 : run (StrongHost.check) 312 4 = true := by decide +kernel
private theorem hosts316 : run (StrongHost.check) 316 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 256 320 := (join (join (join (join (sound hosts256) (sound hosts260)) (join (sound hosts264) (sound hosts268))) (join (join (sound hosts272) (sound hosts276)) (join (sound hosts280) (sound hosts284)))) (join (join (join (sound hosts288) (sound hosts292)) (join (sound hosts296) (sound hosts300))) (join (join (sound hosts304) (sound hosts308)) (join (sound hosts312) (sound hosts316)))))
end TuranK4Minus.StrongChecks7.B4
