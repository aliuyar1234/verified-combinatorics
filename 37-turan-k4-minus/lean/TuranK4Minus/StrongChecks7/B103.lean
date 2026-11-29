import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B103
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6592 : run (StrongHost.check) 6592 4 = true := by decide +kernel
private theorem hosts6596 : run (StrongHost.check) 6596 4 = true := by decide +kernel
private theorem hosts6600 : run (StrongHost.check) 6600 4 = true := by decide +kernel
private theorem hosts6604 : run (StrongHost.check) 6604 4 = true := by decide +kernel
private theorem hosts6608 : run (StrongHost.check) 6608 4 = true := by decide +kernel
private theorem hosts6612 : run (StrongHost.check) 6612 4 = true := by decide +kernel
private theorem hosts6616 : run (StrongHost.check) 6616 4 = true := by decide +kernel
private theorem hosts6620 : run (StrongHost.check) 6620 4 = true := by decide +kernel
private theorem hosts6624 : run (StrongHost.check) 6624 4 = true := by decide +kernel
private theorem hosts6628 : run (StrongHost.check) 6628 4 = true := by decide +kernel
private theorem hosts6632 : run (StrongHost.check) 6632 4 = true := by decide +kernel
private theorem hosts6636 : run (StrongHost.check) 6636 4 = true := by decide +kernel
private theorem hosts6640 : run (StrongHost.check) 6640 4 = true := by decide +kernel
private theorem hosts6644 : run (StrongHost.check) 6644 4 = true := by decide +kernel
private theorem hosts6648 : run (StrongHost.check) 6648 4 = true := by decide +kernel
private theorem hosts6652 : run (StrongHost.check) 6652 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6592 6656 := (join (join (join (join (sound hosts6592) (sound hosts6596)) (join (sound hosts6600) (sound hosts6604))) (join (join (sound hosts6608) (sound hosts6612)) (join (sound hosts6616) (sound hosts6620)))) (join (join (join (sound hosts6624) (sound hosts6628)) (join (sound hosts6632) (sound hosts6636))) (join (join (sound hosts6640) (sound hosts6644)) (join (sound hosts6648) (sound hosts6652)))))
end TuranK4Minus.StrongChecks7.B103
