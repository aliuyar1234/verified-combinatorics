import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B45
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2880 : run (StrongHost.check) 2880 4 = true := by decide +kernel
private theorem hosts2884 : run (StrongHost.check) 2884 4 = true := by decide +kernel
private theorem hosts2888 : run (StrongHost.check) 2888 4 = true := by decide +kernel
private theorem hosts2892 : run (StrongHost.check) 2892 4 = true := by decide +kernel
private theorem hosts2896 : run (StrongHost.check) 2896 4 = true := by decide +kernel
private theorem hosts2900 : run (StrongHost.check) 2900 4 = true := by decide +kernel
private theorem hosts2904 : run (StrongHost.check) 2904 4 = true := by decide +kernel
private theorem hosts2908 : run (StrongHost.check) 2908 4 = true := by decide +kernel
private theorem hosts2912 : run (StrongHost.check) 2912 4 = true := by decide +kernel
private theorem hosts2916 : run (StrongHost.check) 2916 4 = true := by decide +kernel
private theorem hosts2920 : run (StrongHost.check) 2920 4 = true := by decide +kernel
private theorem hosts2924 : run (StrongHost.check) 2924 4 = true := by decide +kernel
private theorem hosts2928 : run (StrongHost.check) 2928 4 = true := by decide +kernel
private theorem hosts2932 : run (StrongHost.check) 2932 4 = true := by decide +kernel
private theorem hosts2936 : run (StrongHost.check) 2936 4 = true := by decide +kernel
private theorem hosts2940 : run (StrongHost.check) 2940 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2880 2944 := (join (join (join (join (sound hosts2880) (sound hosts2884)) (join (sound hosts2888) (sound hosts2892))) (join (join (sound hosts2896) (sound hosts2900)) (join (sound hosts2904) (sound hosts2908)))) (join (join (join (sound hosts2912) (sound hosts2916)) (join (sound hosts2920) (sound hosts2924))) (join (join (sound hosts2928) (sound hosts2932)) (join (sound hosts2936) (sound hosts2940)))))
end TuranK4Minus.StrongChecks7.B45
