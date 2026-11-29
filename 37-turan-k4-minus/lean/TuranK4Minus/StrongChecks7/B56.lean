import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B56
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3584 : run (StrongHost.check) 3584 4 = true := by decide +kernel
private theorem hosts3588 : run (StrongHost.check) 3588 4 = true := by decide +kernel
private theorem hosts3592 : run (StrongHost.check) 3592 4 = true := by decide +kernel
private theorem hosts3596 : run (StrongHost.check) 3596 4 = true := by decide +kernel
private theorem hosts3600 : run (StrongHost.check) 3600 4 = true := by decide +kernel
private theorem hosts3604 : run (StrongHost.check) 3604 4 = true := by decide +kernel
private theorem hosts3608 : run (StrongHost.check) 3608 4 = true := by decide +kernel
private theorem hosts3612 : run (StrongHost.check) 3612 4 = true := by decide +kernel
private theorem hosts3616 : run (StrongHost.check) 3616 4 = true := by decide +kernel
private theorem hosts3620 : run (StrongHost.check) 3620 4 = true := by decide +kernel
private theorem hosts3624 : run (StrongHost.check) 3624 4 = true := by decide +kernel
private theorem hosts3628 : run (StrongHost.check) 3628 4 = true := by decide +kernel
private theorem hosts3632 : run (StrongHost.check) 3632 4 = true := by decide +kernel
private theorem hosts3636 : run (StrongHost.check) 3636 4 = true := by decide +kernel
private theorem hosts3640 : run (StrongHost.check) 3640 4 = true := by decide +kernel
private theorem hosts3644 : run (StrongHost.check) 3644 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3584 3648 := (join (join (join (join (sound hosts3584) (sound hosts3588)) (join (sound hosts3592) (sound hosts3596))) (join (join (sound hosts3600) (sound hosts3604)) (join (sound hosts3608) (sound hosts3612)))) (join (join (join (sound hosts3616) (sound hosts3620)) (join (sound hosts3624) (sound hosts3628))) (join (join (sound hosts3632) (sound hosts3636)) (join (sound hosts3640) (sound hosts3644)))))
end TuranK4Minus.StrongChecks7.B56
