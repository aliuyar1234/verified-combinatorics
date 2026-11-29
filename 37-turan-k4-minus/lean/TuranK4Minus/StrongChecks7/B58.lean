import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B58
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3712 : run (StrongHost.check) 3712 4 = true := by decide +kernel
private theorem hosts3716 : run (StrongHost.check) 3716 4 = true := by decide +kernel
private theorem hosts3720 : run (StrongHost.check) 3720 4 = true := by decide +kernel
private theorem hosts3724 : run (StrongHost.check) 3724 4 = true := by decide +kernel
private theorem hosts3728 : run (StrongHost.check) 3728 4 = true := by decide +kernel
private theorem hosts3732 : run (StrongHost.check) 3732 4 = true := by decide +kernel
private theorem hosts3736 : run (StrongHost.check) 3736 4 = true := by decide +kernel
private theorem hosts3740 : run (StrongHost.check) 3740 4 = true := by decide +kernel
private theorem hosts3744 : run (StrongHost.check) 3744 4 = true := by decide +kernel
private theorem hosts3748 : run (StrongHost.check) 3748 4 = true := by decide +kernel
private theorem hosts3752 : run (StrongHost.check) 3752 4 = true := by decide +kernel
private theorem hosts3756 : run (StrongHost.check) 3756 4 = true := by decide +kernel
private theorem hosts3760 : run (StrongHost.check) 3760 4 = true := by decide +kernel
private theorem hosts3764 : run (StrongHost.check) 3764 4 = true := by decide +kernel
private theorem hosts3768 : run (StrongHost.check) 3768 4 = true := by decide +kernel
private theorem hosts3772 : run (StrongHost.check) 3772 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3712 3776 := (join (join (join (join (sound hosts3712) (sound hosts3716)) (join (sound hosts3720) (sound hosts3724))) (join (join (sound hosts3728) (sound hosts3732)) (join (sound hosts3736) (sound hosts3740)))) (join (join (join (sound hosts3744) (sound hosts3748)) (join (sound hosts3752) (sound hosts3756))) (join (join (sound hosts3760) (sound hosts3764)) (join (sound hosts3768) (sound hosts3772)))))
end TuranK4Minus.StrongChecks7.B58
