import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B14
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts896 : run (StrongHost.check) 896 4 = true := by decide +kernel
private theorem hosts900 : run (StrongHost.check) 900 4 = true := by decide +kernel
private theorem hosts904 : run (StrongHost.check) 904 4 = true := by decide +kernel
private theorem hosts908 : run (StrongHost.check) 908 4 = true := by decide +kernel
private theorem hosts912 : run (StrongHost.check) 912 4 = true := by decide +kernel
private theorem hosts916 : run (StrongHost.check) 916 4 = true := by decide +kernel
private theorem hosts920 : run (StrongHost.check) 920 4 = true := by decide +kernel
private theorem hosts924 : run (StrongHost.check) 924 4 = true := by decide +kernel
private theorem hosts928 : run (StrongHost.check) 928 4 = true := by decide +kernel
private theorem hosts932 : run (StrongHost.check) 932 4 = true := by decide +kernel
private theorem hosts936 : run (StrongHost.check) 936 4 = true := by decide +kernel
private theorem hosts940 : run (StrongHost.check) 940 4 = true := by decide +kernel
private theorem hosts944 : run (StrongHost.check) 944 4 = true := by decide +kernel
private theorem hosts948 : run (StrongHost.check) 948 4 = true := by decide +kernel
private theorem hosts952 : run (StrongHost.check) 952 4 = true := by decide +kernel
private theorem hosts956 : run (StrongHost.check) 956 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 896 960 := (join (join (join (join (sound hosts896) (sound hosts900)) (join (sound hosts904) (sound hosts908))) (join (join (sound hosts912) (sound hosts916)) (join (sound hosts920) (sound hosts924)))) (join (join (join (sound hosts928) (sound hosts932)) (join (sound hosts936) (sound hosts940))) (join (join (sound hosts944) (sound hosts948)) (join (sound hosts952) (sound hosts956)))))
end TuranK4Minus.StrongChecks7.B14
