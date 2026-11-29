import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B115
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7360 : run (StrongHost.check) 7360 4 = true := by decide +kernel
private theorem hosts7364 : run (StrongHost.check) 7364 4 = true := by decide +kernel
private theorem hosts7368 : run (StrongHost.check) 7368 4 = true := by decide +kernel
private theorem hosts7372 : run (StrongHost.check) 7372 4 = true := by decide +kernel
private theorem hosts7376 : run (StrongHost.check) 7376 4 = true := by decide +kernel
private theorem hosts7380 : run (StrongHost.check) 7380 4 = true := by decide +kernel
private theorem hosts7384 : run (StrongHost.check) 7384 4 = true := by decide +kernel
private theorem hosts7388 : run (StrongHost.check) 7388 4 = true := by decide +kernel
private theorem hosts7392 : run (StrongHost.check) 7392 4 = true := by decide +kernel
private theorem hosts7396 : run (StrongHost.check) 7396 4 = true := by decide +kernel
private theorem hosts7400 : run (StrongHost.check) 7400 4 = true := by decide +kernel
private theorem hosts7404 : run (StrongHost.check) 7404 4 = true := by decide +kernel
private theorem hosts7408 : run (StrongHost.check) 7408 4 = true := by decide +kernel
private theorem hosts7412 : run (StrongHost.check) 7412 4 = true := by decide +kernel
private theorem hosts7416 : run (StrongHost.check) 7416 4 = true := by decide +kernel
private theorem hosts7420 : run (StrongHost.check) 7420 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7360 7424 := (join (join (join (join (sound hosts7360) (sound hosts7364)) (join (sound hosts7368) (sound hosts7372))) (join (join (sound hosts7376) (sound hosts7380)) (join (sound hosts7384) (sound hosts7388)))) (join (join (join (sound hosts7392) (sound hosts7396)) (join (sound hosts7400) (sound hosts7404))) (join (join (sound hosts7408) (sound hosts7412)) (join (sound hosts7416) (sound hosts7420)))))
end TuranK4Minus.StrongChecks7.B115
