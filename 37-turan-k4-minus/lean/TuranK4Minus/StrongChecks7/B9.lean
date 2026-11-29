import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B9
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts576 : run (StrongHost.check) 576 4 = true := by decide +kernel
private theorem hosts580 : run (StrongHost.check) 580 4 = true := by decide +kernel
private theorem hosts584 : run (StrongHost.check) 584 4 = true := by decide +kernel
private theorem hosts588 : run (StrongHost.check) 588 4 = true := by decide +kernel
private theorem hosts592 : run (StrongHost.check) 592 4 = true := by decide +kernel
private theorem hosts596 : run (StrongHost.check) 596 4 = true := by decide +kernel
private theorem hosts600 : run (StrongHost.check) 600 4 = true := by decide +kernel
private theorem hosts604 : run (StrongHost.check) 604 4 = true := by decide +kernel
private theorem hosts608 : run (StrongHost.check) 608 4 = true := by decide +kernel
private theorem hosts612 : run (StrongHost.check) 612 4 = true := by decide +kernel
private theorem hosts616 : run (StrongHost.check) 616 4 = true := by decide +kernel
private theorem hosts620 : run (StrongHost.check) 620 4 = true := by decide +kernel
private theorem hosts624 : run (StrongHost.check) 624 4 = true := by decide +kernel
private theorem hosts628 : run (StrongHost.check) 628 4 = true := by decide +kernel
private theorem hosts632 : run (StrongHost.check) 632 4 = true := by decide +kernel
private theorem hosts636 : run (StrongHost.check) 636 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 576 640 := (join (join (join (join (sound hosts576) (sound hosts580)) (join (sound hosts584) (sound hosts588))) (join (join (sound hosts592) (sound hosts596)) (join (sound hosts600) (sound hosts604)))) (join (join (join (sound hosts608) (sound hosts612)) (join (sound hosts616) (sound hosts620))) (join (join (sound hosts624) (sound hosts628)) (join (sound hosts632) (sound hosts636)))))
end TuranK4Minus.StrongChecks7.B9
