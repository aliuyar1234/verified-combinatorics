import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B94
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6016 : run (StrongHost.check) 6016 4 = true := by decide +kernel
private theorem hosts6020 : run (StrongHost.check) 6020 4 = true := by decide +kernel
private theorem hosts6024 : run (StrongHost.check) 6024 4 = true := by decide +kernel
private theorem hosts6028 : run (StrongHost.check) 6028 4 = true := by decide +kernel
private theorem hosts6032 : run (StrongHost.check) 6032 4 = true := by decide +kernel
private theorem hosts6036 : run (StrongHost.check) 6036 4 = true := by decide +kernel
private theorem hosts6040 : run (StrongHost.check) 6040 4 = true := by decide +kernel
private theorem hosts6044 : run (StrongHost.check) 6044 4 = true := by decide +kernel
private theorem hosts6048 : run (StrongHost.check) 6048 4 = true := by decide +kernel
private theorem hosts6052 : run (StrongHost.check) 6052 4 = true := by decide +kernel
private theorem hosts6056 : run (StrongHost.check) 6056 4 = true := by decide +kernel
private theorem hosts6060 : run (StrongHost.check) 6060 4 = true := by decide +kernel
private theorem hosts6064 : run (StrongHost.check) 6064 4 = true := by decide +kernel
private theorem hosts6068 : run (StrongHost.check) 6068 4 = true := by decide +kernel
private theorem hosts6072 : run (StrongHost.check) 6072 4 = true := by decide +kernel
private theorem hosts6076 : run (StrongHost.check) 6076 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6016 6080 := (join (join (join (join (sound hosts6016) (sound hosts6020)) (join (sound hosts6024) (sound hosts6028))) (join (join (sound hosts6032) (sound hosts6036)) (join (sound hosts6040) (sound hosts6044)))) (join (join (join (sound hosts6048) (sound hosts6052)) (join (sound hosts6056) (sound hosts6060))) (join (join (sound hosts6064) (sound hosts6068)) (join (sound hosts6072) (sound hosts6076)))))
end TuranK4Minus.StrongChecks7.B94
