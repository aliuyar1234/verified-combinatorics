import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B10
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts640 : run (StrongHost.check) 640 4 = true := by decide +kernel
private theorem hosts644 : run (StrongHost.check) 644 4 = true := by decide +kernel
private theorem hosts648 : run (StrongHost.check) 648 4 = true := by decide +kernel
private theorem hosts652 : run (StrongHost.check) 652 4 = true := by decide +kernel
private theorem hosts656 : run (StrongHost.check) 656 4 = true := by decide +kernel
private theorem hosts660 : run (StrongHost.check) 660 4 = true := by decide +kernel
private theorem hosts664 : run (StrongHost.check) 664 4 = true := by decide +kernel
private theorem hosts668 : run (StrongHost.check) 668 4 = true := by decide +kernel
private theorem hosts672 : run (StrongHost.check) 672 4 = true := by decide +kernel
private theorem hosts676 : run (StrongHost.check) 676 4 = true := by decide +kernel
private theorem hosts680 : run (StrongHost.check) 680 4 = true := by decide +kernel
private theorem hosts684 : run (StrongHost.check) 684 4 = true := by decide +kernel
private theorem hosts688 : run (StrongHost.check) 688 4 = true := by decide +kernel
private theorem hosts692 : run (StrongHost.check) 692 4 = true := by decide +kernel
private theorem hosts696 : run (StrongHost.check) 696 4 = true := by decide +kernel
private theorem hosts700 : run (StrongHost.check) 700 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 640 704 := (join (join (join (join (sound hosts640) (sound hosts644)) (join (sound hosts648) (sound hosts652))) (join (join (sound hosts656) (sound hosts660)) (join (sound hosts664) (sound hosts668)))) (join (join (join (sound hosts672) (sound hosts676)) (join (sound hosts680) (sound hosts684))) (join (join (sound hosts688) (sound hosts692)) (join (sound hosts696) (sound hosts700)))))
end TuranK4Minus.StrongChecks7.B10
