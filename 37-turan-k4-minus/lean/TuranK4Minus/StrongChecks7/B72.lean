import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B72
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4608 : run (StrongHost.check) 4608 4 = true := by decide +kernel
private theorem hosts4612 : run (StrongHost.check) 4612 4 = true := by decide +kernel
private theorem hosts4616 : run (StrongHost.check) 4616 4 = true := by decide +kernel
private theorem hosts4620 : run (StrongHost.check) 4620 4 = true := by decide +kernel
private theorem hosts4624 : run (StrongHost.check) 4624 4 = true := by decide +kernel
private theorem hosts4628 : run (StrongHost.check) 4628 4 = true := by decide +kernel
private theorem hosts4632 : run (StrongHost.check) 4632 4 = true := by decide +kernel
private theorem hosts4636 : run (StrongHost.check) 4636 4 = true := by decide +kernel
private theorem hosts4640 : run (StrongHost.check) 4640 4 = true := by decide +kernel
private theorem hosts4644 : run (StrongHost.check) 4644 4 = true := by decide +kernel
private theorem hosts4648 : run (StrongHost.check) 4648 4 = true := by decide +kernel
private theorem hosts4652 : run (StrongHost.check) 4652 4 = true := by decide +kernel
private theorem hosts4656 : run (StrongHost.check) 4656 4 = true := by decide +kernel
private theorem hosts4660 : run (StrongHost.check) 4660 4 = true := by decide +kernel
private theorem hosts4664 : run (StrongHost.check) 4664 4 = true := by decide +kernel
private theorem hosts4668 : run (StrongHost.check) 4668 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4608 4672 := (join (join (join (join (sound hosts4608) (sound hosts4612)) (join (sound hosts4616) (sound hosts4620))) (join (join (sound hosts4624) (sound hosts4628)) (join (sound hosts4632) (sound hosts4636)))) (join (join (join (sound hosts4640) (sound hosts4644)) (join (sound hosts4648) (sound hosts4652))) (join (join (sound hosts4656) (sound hosts4660)) (join (sound hosts4664) (sound hosts4668)))))
end TuranK4Minus.StrongChecks7.B72
