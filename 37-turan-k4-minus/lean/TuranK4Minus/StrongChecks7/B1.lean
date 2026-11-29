import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B1
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts64 : run (StrongHost.check) 64 4 = true := by decide +kernel
private theorem hosts68 : run (StrongHost.check) 68 4 = true := by decide +kernel
private theorem hosts72 : run (StrongHost.check) 72 4 = true := by decide +kernel
private theorem hosts76 : run (StrongHost.check) 76 4 = true := by decide +kernel
private theorem hosts80 : run (StrongHost.check) 80 4 = true := by decide +kernel
private theorem hosts84 : run (StrongHost.check) 84 4 = true := by decide +kernel
private theorem hosts88 : run (StrongHost.check) 88 4 = true := by decide +kernel
private theorem hosts92 : run (StrongHost.check) 92 4 = true := by decide +kernel
private theorem hosts96 : run (StrongHost.check) 96 4 = true := by decide +kernel
private theorem hosts100 : run (StrongHost.check) 100 4 = true := by decide +kernel
private theorem hosts104 : run (StrongHost.check) 104 4 = true := by decide +kernel
private theorem hosts108 : run (StrongHost.check) 108 4 = true := by decide +kernel
private theorem hosts112 : run (StrongHost.check) 112 4 = true := by decide +kernel
private theorem hosts116 : run (StrongHost.check) 116 4 = true := by decide +kernel
private theorem hosts120 : run (StrongHost.check) 120 4 = true := by decide +kernel
private theorem hosts124 : run (StrongHost.check) 124 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 64 128 := (join (join (join (join (sound hosts64) (sound hosts68)) (join (sound hosts72) (sound hosts76))) (join (join (sound hosts80) (sound hosts84)) (join (sound hosts88) (sound hosts92)))) (join (join (join (sound hosts96) (sound hosts100)) (join (sound hosts104) (sound hosts108))) (join (join (sound hosts112) (sound hosts116)) (join (sound hosts120) (sound hosts124)))))
end TuranK4Minus.StrongChecks7.B1
