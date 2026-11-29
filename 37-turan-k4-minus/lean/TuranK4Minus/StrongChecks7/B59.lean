import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B59
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3776 : run (StrongHost.check) 3776 4 = true := by decide +kernel
private theorem hosts3780 : run (StrongHost.check) 3780 4 = true := by decide +kernel
private theorem hosts3784 : run (StrongHost.check) 3784 4 = true := by decide +kernel
private theorem hosts3788 : run (StrongHost.check) 3788 4 = true := by decide +kernel
private theorem hosts3792 : run (StrongHost.check) 3792 4 = true := by decide +kernel
private theorem hosts3796 : run (StrongHost.check) 3796 4 = true := by decide +kernel
private theorem hosts3800 : run (StrongHost.check) 3800 4 = true := by decide +kernel
private theorem hosts3804 : run (StrongHost.check) 3804 4 = true := by decide +kernel
private theorem hosts3808 : run (StrongHost.check) 3808 4 = true := by decide +kernel
private theorem hosts3812 : run (StrongHost.check) 3812 4 = true := by decide +kernel
private theorem hosts3816 : run (StrongHost.check) 3816 4 = true := by decide +kernel
private theorem hosts3820 : run (StrongHost.check) 3820 4 = true := by decide +kernel
private theorem hosts3824 : run (StrongHost.check) 3824 4 = true := by decide +kernel
private theorem hosts3828 : run (StrongHost.check) 3828 4 = true := by decide +kernel
private theorem hosts3832 : run (StrongHost.check) 3832 4 = true := by decide +kernel
private theorem hosts3836 : run (StrongHost.check) 3836 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3776 3840 := (join (join (join (join (sound hosts3776) (sound hosts3780)) (join (sound hosts3784) (sound hosts3788))) (join (join (sound hosts3792) (sound hosts3796)) (join (sound hosts3800) (sound hosts3804)))) (join (join (join (sound hosts3808) (sound hosts3812)) (join (sound hosts3816) (sound hosts3820))) (join (join (sound hosts3824) (sound hosts3828)) (join (sound hosts3832) (sound hosts3836)))))
end TuranK4Minus.StrongChecks7.B59
