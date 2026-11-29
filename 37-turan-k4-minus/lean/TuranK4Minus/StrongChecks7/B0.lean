import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B0
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts0 : run (StrongHost.check) 0 4 = true := by decide +kernel
private theorem hosts4 : run (StrongHost.check) 4 4 = true := by decide +kernel
private theorem hosts8 : run (StrongHost.check) 8 4 = true := by decide +kernel
private theorem hosts12 : run (StrongHost.check) 12 4 = true := by decide +kernel
private theorem hosts16 : run (StrongHost.check) 16 4 = true := by decide +kernel
private theorem hosts20 : run (StrongHost.check) 20 4 = true := by decide +kernel
private theorem hosts24 : run (StrongHost.check) 24 4 = true := by decide +kernel
private theorem hosts28 : run (StrongHost.check) 28 4 = true := by decide +kernel
private theorem hosts32 : run (StrongHost.check) 32 4 = true := by decide +kernel
private theorem hosts36 : run (StrongHost.check) 36 4 = true := by decide +kernel
private theorem hosts40 : run (StrongHost.check) 40 4 = true := by decide +kernel
private theorem hosts44 : run (StrongHost.check) 44 4 = true := by decide +kernel
private theorem hosts48 : run (StrongHost.check) 48 4 = true := by decide +kernel
private theorem hosts52 : run (StrongHost.check) 52 4 = true := by decide +kernel
private theorem hosts56 : run (StrongHost.check) 56 4 = true := by decide +kernel
private theorem hosts60 : run (StrongHost.check) 60 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 0 64 := (join (join (join (join (sound hosts0) (sound hosts4)) (join (sound hosts8) (sound hosts12))) (join (join (sound hosts16) (sound hosts20)) (join (sound hosts24) (sound hosts28)))) (join (join (join (sound hosts32) (sound hosts36)) (join (sound hosts40) (sound hosts44))) (join (join (sound hosts48) (sound hosts52)) (join (sound hosts56) (sound hosts60)))))
end TuranK4Minus.StrongChecks7.B0
