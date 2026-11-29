import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B23
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1472 : run (StrongHost.check) 1472 4 = true := by decide +kernel
private theorem hosts1476 : run (StrongHost.check) 1476 4 = true := by decide +kernel
private theorem hosts1480 : run (StrongHost.check) 1480 4 = true := by decide +kernel
private theorem hosts1484 : run (StrongHost.check) 1484 4 = true := by decide +kernel
private theorem hosts1488 : run (StrongHost.check) 1488 4 = true := by decide +kernel
private theorem hosts1492 : run (StrongHost.check) 1492 4 = true := by decide +kernel
private theorem hosts1496 : run (StrongHost.check) 1496 4 = true := by decide +kernel
private theorem hosts1500 : run (StrongHost.check) 1500 4 = true := by decide +kernel
private theorem hosts1504 : run (StrongHost.check) 1504 4 = true := by decide +kernel
private theorem hosts1508 : run (StrongHost.check) 1508 4 = true := by decide +kernel
private theorem hosts1512 : run (StrongHost.check) 1512 4 = true := by decide +kernel
private theorem hosts1516 : run (StrongHost.check) 1516 4 = true := by decide +kernel
private theorem hosts1520 : run (StrongHost.check) 1520 4 = true := by decide +kernel
private theorem hosts1524 : run (StrongHost.check) 1524 4 = true := by decide +kernel
private theorem hosts1528 : run (StrongHost.check) 1528 4 = true := by decide +kernel
private theorem hosts1532 : run (StrongHost.check) 1532 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1472 1536 := (join (join (join (join (sound hosts1472) (sound hosts1476)) (join (sound hosts1480) (sound hosts1484))) (join (join (sound hosts1488) (sound hosts1492)) (join (sound hosts1496) (sound hosts1500)))) (join (join (join (sound hosts1504) (sound hosts1508)) (join (sound hosts1512) (sound hosts1516))) (join (join (sound hosts1520) (sound hosts1524)) (join (sound hosts1528) (sound hosts1532)))))
end TuranK4Minus.StrongChecks7.B23
