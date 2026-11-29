import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B46
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2944 : run (StrongHost.check) 2944 4 = true := by decide +kernel
private theorem hosts2948 : run (StrongHost.check) 2948 4 = true := by decide +kernel
private theorem hosts2952 : run (StrongHost.check) 2952 4 = true := by decide +kernel
private theorem hosts2956 : run (StrongHost.check) 2956 4 = true := by decide +kernel
private theorem hosts2960 : run (StrongHost.check) 2960 4 = true := by decide +kernel
private theorem hosts2964 : run (StrongHost.check) 2964 4 = true := by decide +kernel
private theorem hosts2968 : run (StrongHost.check) 2968 4 = true := by decide +kernel
private theorem hosts2972 : run (StrongHost.check) 2972 4 = true := by decide +kernel
private theorem hosts2976 : run (StrongHost.check) 2976 4 = true := by decide +kernel
private theorem hosts2980 : run (StrongHost.check) 2980 4 = true := by decide +kernel
private theorem hosts2984 : run (StrongHost.check) 2984 4 = true := by decide +kernel
private theorem hosts2988 : run (StrongHost.check) 2988 4 = true := by decide +kernel
private theorem hosts2992 : run (StrongHost.check) 2992 4 = true := by decide +kernel
private theorem hosts2996 : run (StrongHost.check) 2996 4 = true := by decide +kernel
private theorem hosts3000 : run (StrongHost.check) 3000 4 = true := by decide +kernel
private theorem hosts3004 : run (StrongHost.check) 3004 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2944 3008 := (join (join (join (join (sound hosts2944) (sound hosts2948)) (join (sound hosts2952) (sound hosts2956))) (join (join (sound hosts2960) (sound hosts2964)) (join (sound hosts2968) (sound hosts2972)))) (join (join (join (sound hosts2976) (sound hosts2980)) (join (sound hosts2984) (sound hosts2988))) (join (join (sound hosts2992) (sound hosts2996)) (join (sound hosts3000) (sound hosts3004)))))
end TuranK4Minus.StrongChecks7.B46
