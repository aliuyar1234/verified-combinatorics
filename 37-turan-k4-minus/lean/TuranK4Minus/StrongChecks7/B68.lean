import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B68
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4352 : run (StrongHost.check) 4352 4 = true := by decide +kernel
private theorem hosts4356 : run (StrongHost.check) 4356 4 = true := by decide +kernel
private theorem hosts4360 : run (StrongHost.check) 4360 4 = true := by decide +kernel
private theorem hosts4364 : run (StrongHost.check) 4364 4 = true := by decide +kernel
private theorem hosts4368 : run (StrongHost.check) 4368 4 = true := by decide +kernel
private theorem hosts4372 : run (StrongHost.check) 4372 4 = true := by decide +kernel
private theorem hosts4376 : run (StrongHost.check) 4376 4 = true := by decide +kernel
private theorem hosts4380 : run (StrongHost.check) 4380 4 = true := by decide +kernel
private theorem hosts4384 : run (StrongHost.check) 4384 4 = true := by decide +kernel
private theorem hosts4388 : run (StrongHost.check) 4388 4 = true := by decide +kernel
private theorem hosts4392 : run (StrongHost.check) 4392 4 = true := by decide +kernel
private theorem hosts4396 : run (StrongHost.check) 4396 4 = true := by decide +kernel
private theorem hosts4400 : run (StrongHost.check) 4400 4 = true := by decide +kernel
private theorem hosts4404 : run (StrongHost.check) 4404 4 = true := by decide +kernel
private theorem hosts4408 : run (StrongHost.check) 4408 4 = true := by decide +kernel
private theorem hosts4412 : run (StrongHost.check) 4412 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4352 4416 := (join (join (join (join (sound hosts4352) (sound hosts4356)) (join (sound hosts4360) (sound hosts4364))) (join (join (sound hosts4368) (sound hosts4372)) (join (sound hosts4376) (sound hosts4380)))) (join (join (join (sound hosts4384) (sound hosts4388)) (join (sound hosts4392) (sound hosts4396))) (join (join (sound hosts4400) (sound hosts4404)) (join (sound hosts4408) (sound hosts4412)))))
end TuranK4Minus.StrongChecks7.B68
