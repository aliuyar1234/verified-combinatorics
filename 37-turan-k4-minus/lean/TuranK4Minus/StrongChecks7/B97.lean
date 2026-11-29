import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B97
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6208 : run (StrongHost.check) 6208 4 = true := by decide +kernel
private theorem hosts6212 : run (StrongHost.check) 6212 4 = true := by decide +kernel
private theorem hosts6216 : run (StrongHost.check) 6216 4 = true := by decide +kernel
private theorem hosts6220 : run (StrongHost.check) 6220 4 = true := by decide +kernel
private theorem hosts6224 : run (StrongHost.check) 6224 4 = true := by decide +kernel
private theorem hosts6228 : run (StrongHost.check) 6228 4 = true := by decide +kernel
private theorem hosts6232 : run (StrongHost.check) 6232 4 = true := by decide +kernel
private theorem hosts6236 : run (StrongHost.check) 6236 4 = true := by decide +kernel
private theorem hosts6240 : run (StrongHost.check) 6240 4 = true := by decide +kernel
private theorem hosts6244 : run (StrongHost.check) 6244 4 = true := by decide +kernel
private theorem hosts6248 : run (StrongHost.check) 6248 4 = true := by decide +kernel
private theorem hosts6252 : run (StrongHost.check) 6252 4 = true := by decide +kernel
private theorem hosts6256 : run (StrongHost.check) 6256 4 = true := by decide +kernel
private theorem hosts6260 : run (StrongHost.check) 6260 4 = true := by decide +kernel
private theorem hosts6264 : run (StrongHost.check) 6264 4 = true := by decide +kernel
private theorem hosts6268 : run (StrongHost.check) 6268 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6208 6272 := (join (join (join (join (sound hosts6208) (sound hosts6212)) (join (sound hosts6216) (sound hosts6220))) (join (join (sound hosts6224) (sound hosts6228)) (join (sound hosts6232) (sound hosts6236)))) (join (join (join (sound hosts6240) (sound hosts6244)) (join (sound hosts6248) (sound hosts6252))) (join (join (sound hosts6256) (sound hosts6260)) (join (sound hosts6264) (sound hosts6268)))))
end TuranK4Minus.StrongChecks7.B97
