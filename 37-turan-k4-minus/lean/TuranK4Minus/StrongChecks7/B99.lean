import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B99
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6336 : run (StrongHost.check) 6336 4 = true := by decide +kernel
private theorem hosts6340 : run (StrongHost.check) 6340 4 = true := by decide +kernel
private theorem hosts6344 : run (StrongHost.check) 6344 4 = true := by decide +kernel
private theorem hosts6348 : run (StrongHost.check) 6348 4 = true := by decide +kernel
private theorem hosts6352 : run (StrongHost.check) 6352 4 = true := by decide +kernel
private theorem hosts6356 : run (StrongHost.check) 6356 4 = true := by decide +kernel
private theorem hosts6360 : run (StrongHost.check) 6360 4 = true := by decide +kernel
private theorem hosts6364 : run (StrongHost.check) 6364 4 = true := by decide +kernel
private theorem hosts6368 : run (StrongHost.check) 6368 4 = true := by decide +kernel
private theorem hosts6372 : run (StrongHost.check) 6372 4 = true := by decide +kernel
private theorem hosts6376 : run (StrongHost.check) 6376 4 = true := by decide +kernel
private theorem hosts6380 : run (StrongHost.check) 6380 4 = true := by decide +kernel
private theorem hosts6384 : run (StrongHost.check) 6384 4 = true := by decide +kernel
private theorem hosts6388 : run (StrongHost.check) 6388 4 = true := by decide +kernel
private theorem hosts6392 : run (StrongHost.check) 6392 4 = true := by decide +kernel
private theorem hosts6396 : run (StrongHost.check) 6396 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6336 6400 := (join (join (join (join (sound hosts6336) (sound hosts6340)) (join (sound hosts6344) (sound hosts6348))) (join (join (sound hosts6352) (sound hosts6356)) (join (sound hosts6360) (sound hosts6364)))) (join (join (join (sound hosts6368) (sound hosts6372)) (join (sound hosts6376) (sound hosts6380))) (join (join (sound hosts6384) (sound hosts6388)) (join (sound hosts6392) (sound hosts6396)))))
end TuranK4Minus.StrongChecks7.B99
