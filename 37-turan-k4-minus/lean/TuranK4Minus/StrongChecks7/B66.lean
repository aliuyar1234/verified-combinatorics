import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B66
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4224 : run (StrongHost.check) 4224 4 = true := by decide +kernel
private theorem hosts4228 : run (StrongHost.check) 4228 4 = true := by decide +kernel
private theorem hosts4232 : run (StrongHost.check) 4232 4 = true := by decide +kernel
private theorem hosts4236 : run (StrongHost.check) 4236 4 = true := by decide +kernel
private theorem hosts4240 : run (StrongHost.check) 4240 4 = true := by decide +kernel
private theorem hosts4244 : run (StrongHost.check) 4244 4 = true := by decide +kernel
private theorem hosts4248 : run (StrongHost.check) 4248 4 = true := by decide +kernel
private theorem hosts4252 : run (StrongHost.check) 4252 4 = true := by decide +kernel
private theorem hosts4256 : run (StrongHost.check) 4256 4 = true := by decide +kernel
private theorem hosts4260 : run (StrongHost.check) 4260 4 = true := by decide +kernel
private theorem hosts4264 : run (StrongHost.check) 4264 4 = true := by decide +kernel
private theorem hosts4268 : run (StrongHost.check) 4268 4 = true := by decide +kernel
private theorem hosts4272 : run (StrongHost.check) 4272 4 = true := by decide +kernel
private theorem hosts4276 : run (StrongHost.check) 4276 4 = true := by decide +kernel
private theorem hosts4280 : run (StrongHost.check) 4280 4 = true := by decide +kernel
private theorem hosts4284 : run (StrongHost.check) 4284 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4224 4288 := (join (join (join (join (sound hosts4224) (sound hosts4228)) (join (sound hosts4232) (sound hosts4236))) (join (join (sound hosts4240) (sound hosts4244)) (join (sound hosts4248) (sound hosts4252)))) (join (join (join (sound hosts4256) (sound hosts4260)) (join (sound hosts4264) (sound hosts4268))) (join (join (sound hosts4272) (sound hosts4276)) (join (sound hosts4280) (sound hosts4284)))))
end TuranK4Minus.StrongChecks7.B66
