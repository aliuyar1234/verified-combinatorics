import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B21
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1344 : run (StrongHost.check) 1344 4 = true := by decide +kernel
private theorem hosts1348 : run (StrongHost.check) 1348 4 = true := by decide +kernel
private theorem hosts1352 : run (StrongHost.check) 1352 4 = true := by decide +kernel
private theorem hosts1356 : run (StrongHost.check) 1356 4 = true := by decide +kernel
private theorem hosts1360 : run (StrongHost.check) 1360 4 = true := by decide +kernel
private theorem hosts1364 : run (StrongHost.check) 1364 4 = true := by decide +kernel
private theorem hosts1368 : run (StrongHost.check) 1368 4 = true := by decide +kernel
private theorem hosts1372 : run (StrongHost.check) 1372 4 = true := by decide +kernel
private theorem hosts1376 : run (StrongHost.check) 1376 4 = true := by decide +kernel
private theorem hosts1380 : run (StrongHost.check) 1380 4 = true := by decide +kernel
private theorem hosts1384 : run (StrongHost.check) 1384 4 = true := by decide +kernel
private theorem hosts1388 : run (StrongHost.check) 1388 4 = true := by decide +kernel
private theorem hosts1392 : run (StrongHost.check) 1392 4 = true := by decide +kernel
private theorem hosts1396 : run (StrongHost.check) 1396 4 = true := by decide +kernel
private theorem hosts1400 : run (StrongHost.check) 1400 4 = true := by decide +kernel
private theorem hosts1404 : run (StrongHost.check) 1404 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1344 1408 := (join (join (join (join (sound hosts1344) (sound hosts1348)) (join (sound hosts1352) (sound hosts1356))) (join (join (sound hosts1360) (sound hosts1364)) (join (sound hosts1368) (sound hosts1372)))) (join (join (join (sound hosts1376) (sound hosts1380)) (join (sound hosts1384) (sound hosts1388))) (join (join (sound hosts1392) (sound hosts1396)) (join (sound hosts1400) (sound hosts1404)))))
end TuranK4Minus.StrongChecks7.B21
