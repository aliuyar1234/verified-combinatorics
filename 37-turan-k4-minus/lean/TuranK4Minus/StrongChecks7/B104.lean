import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B104
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6656 : run (StrongHost.check) 6656 4 = true := by decide +kernel
private theorem hosts6660 : run (StrongHost.check) 6660 4 = true := by decide +kernel
private theorem hosts6664 : run (StrongHost.check) 6664 4 = true := by decide +kernel
private theorem hosts6668 : run (StrongHost.check) 6668 4 = true := by decide +kernel
private theorem hosts6672 : run (StrongHost.check) 6672 4 = true := by decide +kernel
private theorem hosts6676 : run (StrongHost.check) 6676 4 = true := by decide +kernel
private theorem hosts6680 : run (StrongHost.check) 6680 4 = true := by decide +kernel
private theorem hosts6684 : run (StrongHost.check) 6684 4 = true := by decide +kernel
private theorem hosts6688 : run (StrongHost.check) 6688 4 = true := by decide +kernel
private theorem hosts6692 : run (StrongHost.check) 6692 4 = true := by decide +kernel
private theorem hosts6696 : run (StrongHost.check) 6696 4 = true := by decide +kernel
private theorem hosts6700 : run (StrongHost.check) 6700 4 = true := by decide +kernel
private theorem hosts6704 : run (StrongHost.check) 6704 4 = true := by decide +kernel
private theorem hosts6708 : run (StrongHost.check) 6708 4 = true := by decide +kernel
private theorem hosts6712 : run (StrongHost.check) 6712 4 = true := by decide +kernel
private theorem hosts6716 : run (StrongHost.check) 6716 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6656 6720 := (join (join (join (join (sound hosts6656) (sound hosts6660)) (join (sound hosts6664) (sound hosts6668))) (join (join (sound hosts6672) (sound hosts6676)) (join (sound hosts6680) (sound hosts6684)))) (join (join (join (sound hosts6688) (sound hosts6692)) (join (sound hosts6696) (sound hosts6700))) (join (join (sound hosts6704) (sound hosts6708)) (join (sound hosts6712) (sound hosts6716)))))
end TuranK4Minus.StrongChecks7.B104
