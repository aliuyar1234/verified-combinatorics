import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B114
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7296 : run (StrongHost.check) 7296 4 = true := by decide +kernel
private theorem hosts7300 : run (StrongHost.check) 7300 4 = true := by decide +kernel
private theorem hosts7304 : run (StrongHost.check) 7304 4 = true := by decide +kernel
private theorem hosts7308 : run (StrongHost.check) 7308 4 = true := by decide +kernel
private theorem hosts7312 : run (StrongHost.check) 7312 4 = true := by decide +kernel
private theorem hosts7316 : run (StrongHost.check) 7316 4 = true := by decide +kernel
private theorem hosts7320 : run (StrongHost.check) 7320 4 = true := by decide +kernel
private theorem hosts7324 : run (StrongHost.check) 7324 4 = true := by decide +kernel
private theorem hosts7328 : run (StrongHost.check) 7328 4 = true := by decide +kernel
private theorem hosts7332 : run (StrongHost.check) 7332 4 = true := by decide +kernel
private theorem hosts7336 : run (StrongHost.check) 7336 4 = true := by decide +kernel
private theorem hosts7340 : run (StrongHost.check) 7340 4 = true := by decide +kernel
private theorem hosts7344 : run (StrongHost.check) 7344 4 = true := by decide +kernel
private theorem hosts7348 : run (StrongHost.check) 7348 4 = true := by decide +kernel
private theorem hosts7352 : run (StrongHost.check) 7352 4 = true := by decide +kernel
private theorem hosts7356 : run (StrongHost.check) 7356 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7296 7360 := (join (join (join (join (sound hosts7296) (sound hosts7300)) (join (sound hosts7304) (sound hosts7308))) (join (join (sound hosts7312) (sound hosts7316)) (join (sound hosts7320) (sound hosts7324)))) (join (join (join (sound hosts7328) (sound hosts7332)) (join (sound hosts7336) (sound hosts7340))) (join (join (sound hosts7344) (sound hosts7348)) (join (sound hosts7352) (sound hosts7356)))))
end TuranK4Minus.StrongChecks7.B114
