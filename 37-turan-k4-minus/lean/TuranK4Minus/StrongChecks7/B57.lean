import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B57
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3648 : run (StrongHost.check) 3648 4 = true := by decide +kernel
private theorem hosts3652 : run (StrongHost.check) 3652 4 = true := by decide +kernel
private theorem hosts3656 : run (StrongHost.check) 3656 4 = true := by decide +kernel
private theorem hosts3660 : run (StrongHost.check) 3660 4 = true := by decide +kernel
private theorem hosts3664 : run (StrongHost.check) 3664 4 = true := by decide +kernel
private theorem hosts3668 : run (StrongHost.check) 3668 4 = true := by decide +kernel
private theorem hosts3672 : run (StrongHost.check) 3672 4 = true := by decide +kernel
private theorem hosts3676 : run (StrongHost.check) 3676 4 = true := by decide +kernel
private theorem hosts3680 : run (StrongHost.check) 3680 4 = true := by decide +kernel
private theorem hosts3684 : run (StrongHost.check) 3684 4 = true := by decide +kernel
private theorem hosts3688 : run (StrongHost.check) 3688 4 = true := by decide +kernel
private theorem hosts3692 : run (StrongHost.check) 3692 4 = true := by decide +kernel
private theorem hosts3696 : run (StrongHost.check) 3696 4 = true := by decide +kernel
private theorem hosts3700 : run (StrongHost.check) 3700 4 = true := by decide +kernel
private theorem hosts3704 : run (StrongHost.check) 3704 4 = true := by decide +kernel
private theorem hosts3708 : run (StrongHost.check) 3708 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3648 3712 := (join (join (join (join (sound hosts3648) (sound hosts3652)) (join (sound hosts3656) (sound hosts3660))) (join (join (sound hosts3664) (sound hosts3668)) (join (sound hosts3672) (sound hosts3676)))) (join (join (join (sound hosts3680) (sound hosts3684)) (join (sound hosts3688) (sound hosts3692))) (join (join (sound hosts3696) (sound hosts3700)) (join (sound hosts3704) (sound hosts3708)))))
end TuranK4Minus.StrongChecks7.B57
