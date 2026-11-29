import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B67
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4288 : run (StrongHost.check) 4288 4 = true := by decide +kernel
private theorem hosts4292 : run (StrongHost.check) 4292 4 = true := by decide +kernel
private theorem hosts4296 : run (StrongHost.check) 4296 4 = true := by decide +kernel
private theorem hosts4300 : run (StrongHost.check) 4300 4 = true := by decide +kernel
private theorem hosts4304 : run (StrongHost.check) 4304 4 = true := by decide +kernel
private theorem hosts4308 : run (StrongHost.check) 4308 4 = true := by decide +kernel
private theorem hosts4312 : run (StrongHost.check) 4312 4 = true := by decide +kernel
private theorem hosts4316 : run (StrongHost.check) 4316 4 = true := by decide +kernel
private theorem hosts4320 : run (StrongHost.check) 4320 4 = true := by decide +kernel
private theorem hosts4324 : run (StrongHost.check) 4324 4 = true := by decide +kernel
private theorem hosts4328 : run (StrongHost.check) 4328 4 = true := by decide +kernel
private theorem hosts4332 : run (StrongHost.check) 4332 4 = true := by decide +kernel
private theorem hosts4336 : run (StrongHost.check) 4336 4 = true := by decide +kernel
private theorem hosts4340 : run (StrongHost.check) 4340 4 = true := by decide +kernel
private theorem hosts4344 : run (StrongHost.check) 4344 4 = true := by decide +kernel
private theorem hosts4348 : run (StrongHost.check) 4348 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4288 4352 := (join (join (join (join (sound hosts4288) (sound hosts4292)) (join (sound hosts4296) (sound hosts4300))) (join (join (sound hosts4304) (sound hosts4308)) (join (sound hosts4312) (sound hosts4316)))) (join (join (join (sound hosts4320) (sound hosts4324)) (join (sound hosts4328) (sound hosts4332))) (join (join (sound hosts4336) (sound hosts4340)) (join (sound hosts4344) (sound hosts4348)))))
end TuranK4Minus.StrongChecks7.B67
