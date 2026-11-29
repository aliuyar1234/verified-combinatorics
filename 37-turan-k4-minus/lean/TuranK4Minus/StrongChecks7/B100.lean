import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B100
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6400 : run (StrongHost.check) 6400 4 = true := by decide +kernel
private theorem hosts6404 : run (StrongHost.check) 6404 4 = true := by decide +kernel
private theorem hosts6408 : run (StrongHost.check) 6408 4 = true := by decide +kernel
private theorem hosts6412 : run (StrongHost.check) 6412 4 = true := by decide +kernel
private theorem hosts6416 : run (StrongHost.check) 6416 4 = true := by decide +kernel
private theorem hosts6420 : run (StrongHost.check) 6420 4 = true := by decide +kernel
private theorem hosts6424 : run (StrongHost.check) 6424 4 = true := by decide +kernel
private theorem hosts6428 : run (StrongHost.check) 6428 4 = true := by decide +kernel
private theorem hosts6432 : run (StrongHost.check) 6432 4 = true := by decide +kernel
private theorem hosts6436 : run (StrongHost.check) 6436 4 = true := by decide +kernel
private theorem hosts6440 : run (StrongHost.check) 6440 4 = true := by decide +kernel
private theorem hosts6444 : run (StrongHost.check) 6444 4 = true := by decide +kernel
private theorem hosts6448 : run (StrongHost.check) 6448 4 = true := by decide +kernel
private theorem hosts6452 : run (StrongHost.check) 6452 4 = true := by decide +kernel
private theorem hosts6456 : run (StrongHost.check) 6456 4 = true := by decide +kernel
private theorem hosts6460 : run (StrongHost.check) 6460 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6400 6464 := (join (join (join (join (sound hosts6400) (sound hosts6404)) (join (sound hosts6408) (sound hosts6412))) (join (join (sound hosts6416) (sound hosts6420)) (join (sound hosts6424) (sound hosts6428)))) (join (join (join (sound hosts6432) (sound hosts6436)) (join (sound hosts6440) (sound hosts6444))) (join (join (sound hosts6448) (sound hosts6452)) (join (sound hosts6456) (sound hosts6460)))))
end TuranK4Minus.StrongChecks7.B100
