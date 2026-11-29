import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B92
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5888 : run (StrongHost.check) 5888 4 = true := by decide +kernel
private theorem hosts5892 : run (StrongHost.check) 5892 4 = true := by decide +kernel
private theorem hosts5896 : run (StrongHost.check) 5896 4 = true := by decide +kernel
private theorem hosts5900 : run (StrongHost.check) 5900 4 = true := by decide +kernel
private theorem hosts5904 : run (StrongHost.check) 5904 4 = true := by decide +kernel
private theorem hosts5908 : run (StrongHost.check) 5908 4 = true := by decide +kernel
private theorem hosts5912 : run (StrongHost.check) 5912 4 = true := by decide +kernel
private theorem hosts5916 : run (StrongHost.check) 5916 4 = true := by decide +kernel
private theorem hosts5920 : run (StrongHost.check) 5920 4 = true := by decide +kernel
private theorem hosts5924 : run (StrongHost.check) 5924 4 = true := by decide +kernel
private theorem hosts5928 : run (StrongHost.check) 5928 4 = true := by decide +kernel
private theorem hosts5932 : run (StrongHost.check) 5932 4 = true := by decide +kernel
private theorem hosts5936 : run (StrongHost.check) 5936 4 = true := by decide +kernel
private theorem hosts5940 : run (StrongHost.check) 5940 4 = true := by decide +kernel
private theorem hosts5944 : run (StrongHost.check) 5944 4 = true := by decide +kernel
private theorem hosts5948 : run (StrongHost.check) 5948 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5888 5952 := (join (join (join (join (sound hosts5888) (sound hosts5892)) (join (sound hosts5896) (sound hosts5900))) (join (join (sound hosts5904) (sound hosts5908)) (join (sound hosts5912) (sound hosts5916)))) (join (join (join (sound hosts5920) (sound hosts5924)) (join (sound hosts5928) (sound hosts5932))) (join (join (sound hosts5936) (sound hosts5940)) (join (sound hosts5944) (sound hosts5948)))))
end TuranK4Minus.StrongChecks7.B92
