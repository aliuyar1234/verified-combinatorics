import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B60
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3840 : run (StrongHost.check) 3840 4 = true := by decide +kernel
private theorem hosts3844 : run (StrongHost.check) 3844 4 = true := by decide +kernel
private theorem hosts3848 : run (StrongHost.check) 3848 4 = true := by decide +kernel
private theorem hosts3852 : run (StrongHost.check) 3852 4 = true := by decide +kernel
private theorem hosts3856 : run (StrongHost.check) 3856 4 = true := by decide +kernel
private theorem hosts3860 : run (StrongHost.check) 3860 4 = true := by decide +kernel
private theorem hosts3864 : run (StrongHost.check) 3864 4 = true := by decide +kernel
private theorem hosts3868 : run (StrongHost.check) 3868 4 = true := by decide +kernel
private theorem hosts3872 : run (StrongHost.check) 3872 4 = true := by decide +kernel
private theorem hosts3876 : run (StrongHost.check) 3876 4 = true := by decide +kernel
private theorem hosts3880 : run (StrongHost.check) 3880 4 = true := by decide +kernel
private theorem hosts3884 : run (StrongHost.check) 3884 4 = true := by decide +kernel
private theorem hosts3888 : run (StrongHost.check) 3888 4 = true := by decide +kernel
private theorem hosts3892 : run (StrongHost.check) 3892 4 = true := by decide +kernel
private theorem hosts3896 : run (StrongHost.check) 3896 4 = true := by decide +kernel
private theorem hosts3900 : run (StrongHost.check) 3900 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3840 3904 := (join (join (join (join (sound hosts3840) (sound hosts3844)) (join (sound hosts3848) (sound hosts3852))) (join (join (sound hosts3856) (sound hosts3860)) (join (sound hosts3864) (sound hosts3868)))) (join (join (join (sound hosts3872) (sound hosts3876)) (join (sound hosts3880) (sound hosts3884))) (join (join (sound hosts3888) (sound hosts3892)) (join (sound hosts3896) (sound hosts3900)))))
end TuranK4Minus.StrongChecks7.B60
