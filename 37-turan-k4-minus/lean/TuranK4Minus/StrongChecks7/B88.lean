import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B88
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5632 : run (StrongHost.check) 5632 4 = true := by decide +kernel
private theorem hosts5636 : run (StrongHost.check) 5636 4 = true := by decide +kernel
private theorem hosts5640 : run (StrongHost.check) 5640 4 = true := by decide +kernel
private theorem hosts5644 : run (StrongHost.check) 5644 4 = true := by decide +kernel
private theorem hosts5648 : run (StrongHost.check) 5648 4 = true := by decide +kernel
private theorem hosts5652 : run (StrongHost.check) 5652 4 = true := by decide +kernel
private theorem hosts5656 : run (StrongHost.check) 5656 4 = true := by decide +kernel
private theorem hosts5660 : run (StrongHost.check) 5660 4 = true := by decide +kernel
private theorem hosts5664 : run (StrongHost.check) 5664 4 = true := by decide +kernel
private theorem hosts5668 : run (StrongHost.check) 5668 4 = true := by decide +kernel
private theorem hosts5672 : run (StrongHost.check) 5672 4 = true := by decide +kernel
private theorem hosts5676 : run (StrongHost.check) 5676 4 = true := by decide +kernel
private theorem hosts5680 : run (StrongHost.check) 5680 4 = true := by decide +kernel
private theorem hosts5684 : run (StrongHost.check) 5684 4 = true := by decide +kernel
private theorem hosts5688 : run (StrongHost.check) 5688 4 = true := by decide +kernel
private theorem hosts5692 : run (StrongHost.check) 5692 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5632 5696 := (join (join (join (join (sound hosts5632) (sound hosts5636)) (join (sound hosts5640) (sound hosts5644))) (join (join (sound hosts5648) (sound hosts5652)) (join (sound hosts5656) (sound hosts5660)))) (join (join (join (sound hosts5664) (sound hosts5668)) (join (sound hosts5672) (sound hosts5676))) (join (join (sound hosts5680) (sound hosts5684)) (join (sound hosts5688) (sound hosts5692)))))
end TuranK4Minus.StrongChecks7.B88
