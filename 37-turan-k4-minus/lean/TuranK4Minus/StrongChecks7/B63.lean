import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B63
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4032 : run (StrongHost.check) 4032 4 = true := by decide +kernel
private theorem hosts4036 : run (StrongHost.check) 4036 4 = true := by decide +kernel
private theorem hosts4040 : run (StrongHost.check) 4040 4 = true := by decide +kernel
private theorem hosts4044 : run (StrongHost.check) 4044 4 = true := by decide +kernel
private theorem hosts4048 : run (StrongHost.check) 4048 4 = true := by decide +kernel
private theorem hosts4052 : run (StrongHost.check) 4052 4 = true := by decide +kernel
private theorem hosts4056 : run (StrongHost.check) 4056 4 = true := by decide +kernel
private theorem hosts4060 : run (StrongHost.check) 4060 4 = true := by decide +kernel
private theorem hosts4064 : run (StrongHost.check) 4064 4 = true := by decide +kernel
private theorem hosts4068 : run (StrongHost.check) 4068 4 = true := by decide +kernel
private theorem hosts4072 : run (StrongHost.check) 4072 4 = true := by decide +kernel
private theorem hosts4076 : run (StrongHost.check) 4076 4 = true := by decide +kernel
private theorem hosts4080 : run (StrongHost.check) 4080 4 = true := by decide +kernel
private theorem hosts4084 : run (StrongHost.check) 4084 4 = true := by decide +kernel
private theorem hosts4088 : run (StrongHost.check) 4088 4 = true := by decide +kernel
private theorem hosts4092 : run (StrongHost.check) 4092 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4032 4096 := (join (join (join (join (sound hosts4032) (sound hosts4036)) (join (sound hosts4040) (sound hosts4044))) (join (join (sound hosts4048) (sound hosts4052)) (join (sound hosts4056) (sound hosts4060)))) (join (join (join (sound hosts4064) (sound hosts4068)) (join (sound hosts4072) (sound hosts4076))) (join (join (sound hosts4080) (sound hosts4084)) (join (sound hosts4088) (sound hosts4092)))))
end TuranK4Minus.StrongChecks7.B63
