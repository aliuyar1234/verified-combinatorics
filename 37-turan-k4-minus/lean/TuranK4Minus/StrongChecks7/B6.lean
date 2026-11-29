import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B6
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts384 : run (StrongHost.check) 384 4 = true := by decide +kernel
private theorem hosts388 : run (StrongHost.check) 388 4 = true := by decide +kernel
private theorem hosts392 : run (StrongHost.check) 392 4 = true := by decide +kernel
private theorem hosts396 : run (StrongHost.check) 396 4 = true := by decide +kernel
private theorem hosts400 : run (StrongHost.check) 400 4 = true := by decide +kernel
private theorem hosts404 : run (StrongHost.check) 404 4 = true := by decide +kernel
private theorem hosts408 : run (StrongHost.check) 408 4 = true := by decide +kernel
private theorem hosts412 : run (StrongHost.check) 412 4 = true := by decide +kernel
private theorem hosts416 : run (StrongHost.check) 416 4 = true := by decide +kernel
private theorem hosts420 : run (StrongHost.check) 420 4 = true := by decide +kernel
private theorem hosts424 : run (StrongHost.check) 424 4 = true := by decide +kernel
private theorem hosts428 : run (StrongHost.check) 428 4 = true := by decide +kernel
private theorem hosts432 : run (StrongHost.check) 432 4 = true := by decide +kernel
private theorem hosts436 : run (StrongHost.check) 436 4 = true := by decide +kernel
private theorem hosts440 : run (StrongHost.check) 440 4 = true := by decide +kernel
private theorem hosts444 : run (StrongHost.check) 444 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 384 448 := (join (join (join (join (sound hosts384) (sound hosts388)) (join (sound hosts392) (sound hosts396))) (join (join (sound hosts400) (sound hosts404)) (join (sound hosts408) (sound hosts412)))) (join (join (join (sound hosts416) (sound hosts420)) (join (sound hosts424) (sound hosts428))) (join (join (sound hosts432) (sound hosts436)) (join (sound hosts440) (sound hosts444)))))
end TuranK4Minus.StrongChecks7.B6
