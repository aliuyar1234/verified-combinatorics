import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B62
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3968 : run (StrongHost.check) 3968 4 = true := by decide +kernel
private theorem hosts3972 : run (StrongHost.check) 3972 4 = true := by decide +kernel
private theorem hosts3976 : run (StrongHost.check) 3976 4 = true := by decide +kernel
private theorem hosts3980 : run (StrongHost.check) 3980 4 = true := by decide +kernel
private theorem hosts3984 : run (StrongHost.check) 3984 4 = true := by decide +kernel
private theorem hosts3988 : run (StrongHost.check) 3988 4 = true := by decide +kernel
private theorem hosts3992 : run (StrongHost.check) 3992 4 = true := by decide +kernel
private theorem hosts3996 : run (StrongHost.check) 3996 4 = true := by decide +kernel
private theorem hosts4000 : run (StrongHost.check) 4000 4 = true := by decide +kernel
private theorem hosts4004 : run (StrongHost.check) 4004 4 = true := by decide +kernel
private theorem hosts4008 : run (StrongHost.check) 4008 4 = true := by decide +kernel
private theorem hosts4012 : run (StrongHost.check) 4012 4 = true := by decide +kernel
private theorem hosts4016 : run (StrongHost.check) 4016 4 = true := by decide +kernel
private theorem hosts4020 : run (StrongHost.check) 4020 4 = true := by decide +kernel
private theorem hosts4024 : run (StrongHost.check) 4024 4 = true := by decide +kernel
private theorem hosts4028 : run (StrongHost.check) 4028 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3968 4032 := (join (join (join (join (sound hosts3968) (sound hosts3972)) (join (sound hosts3976) (sound hosts3980))) (join (join (sound hosts3984) (sound hosts3988)) (join (sound hosts3992) (sound hosts3996)))) (join (join (join (sound hosts4000) (sound hosts4004)) (join (sound hosts4008) (sound hosts4012))) (join (join (sound hosts4016) (sound hosts4020)) (join (sound hosts4024) (sound hosts4028)))))
end TuranK4Minus.StrongChecks7.B62
