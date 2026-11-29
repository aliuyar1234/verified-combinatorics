import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B76
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4864 : run (StrongHost.check) 4864 4 = true := by decide +kernel
private theorem hosts4868 : run (StrongHost.check) 4868 4 = true := by decide +kernel
private theorem hosts4872 : run (StrongHost.check) 4872 4 = true := by decide +kernel
private theorem hosts4876 : run (StrongHost.check) 4876 4 = true := by decide +kernel
private theorem hosts4880 : run (StrongHost.check) 4880 4 = true := by decide +kernel
private theorem hosts4884 : run (StrongHost.check) 4884 4 = true := by decide +kernel
private theorem hosts4888 : run (StrongHost.check) 4888 4 = true := by decide +kernel
private theorem hosts4892 : run (StrongHost.check) 4892 4 = true := by decide +kernel
private theorem hosts4896 : run (StrongHost.check) 4896 4 = true := by decide +kernel
private theorem hosts4900 : run (StrongHost.check) 4900 4 = true := by decide +kernel
private theorem hosts4904 : run (StrongHost.check) 4904 4 = true := by decide +kernel
private theorem hosts4908 : run (StrongHost.check) 4908 4 = true := by decide +kernel
private theorem hosts4912 : run (StrongHost.check) 4912 4 = true := by decide +kernel
private theorem hosts4916 : run (StrongHost.check) 4916 4 = true := by decide +kernel
private theorem hosts4920 : run (StrongHost.check) 4920 4 = true := by decide +kernel
private theorem hosts4924 : run (StrongHost.check) 4924 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4864 4928 := (join (join (join (join (sound hosts4864) (sound hosts4868)) (join (sound hosts4872) (sound hosts4876))) (join (join (sound hosts4880) (sound hosts4884)) (join (sound hosts4888) (sound hosts4892)))) (join (join (join (sound hosts4896) (sound hosts4900)) (join (sound hosts4904) (sound hosts4908))) (join (join (sound hosts4912) (sound hosts4916)) (join (sound hosts4920) (sound hosts4924)))))
end TuranK4Minus.StrongChecks7.B76
