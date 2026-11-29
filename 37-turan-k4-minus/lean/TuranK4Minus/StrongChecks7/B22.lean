import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B22
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1408 : run (StrongHost.check) 1408 4 = true := by decide +kernel
private theorem hosts1412 : run (StrongHost.check) 1412 4 = true := by decide +kernel
private theorem hosts1416 : run (StrongHost.check) 1416 4 = true := by decide +kernel
private theorem hosts1420 : run (StrongHost.check) 1420 4 = true := by decide +kernel
private theorem hosts1424 : run (StrongHost.check) 1424 4 = true := by decide +kernel
private theorem hosts1428 : run (StrongHost.check) 1428 4 = true := by decide +kernel
private theorem hosts1432 : run (StrongHost.check) 1432 4 = true := by decide +kernel
private theorem hosts1436 : run (StrongHost.check) 1436 4 = true := by decide +kernel
private theorem hosts1440 : run (StrongHost.check) 1440 4 = true := by decide +kernel
private theorem hosts1444 : run (StrongHost.check) 1444 4 = true := by decide +kernel
private theorem hosts1448 : run (StrongHost.check) 1448 4 = true := by decide +kernel
private theorem hosts1452 : run (StrongHost.check) 1452 4 = true := by decide +kernel
private theorem hosts1456 : run (StrongHost.check) 1456 4 = true := by decide +kernel
private theorem hosts1460 : run (StrongHost.check) 1460 4 = true := by decide +kernel
private theorem hosts1464 : run (StrongHost.check) 1464 4 = true := by decide +kernel
private theorem hosts1468 : run (StrongHost.check) 1468 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1408 1472 := (join (join (join (join (sound hosts1408) (sound hosts1412)) (join (sound hosts1416) (sound hosts1420))) (join (join (sound hosts1424) (sound hosts1428)) (join (sound hosts1432) (sound hosts1436)))) (join (join (join (sound hosts1440) (sound hosts1444)) (join (sound hosts1448) (sound hosts1452))) (join (join (sound hosts1456) (sound hosts1460)) (join (sound hosts1464) (sound hosts1468)))))
end TuranK4Minus.StrongChecks7.B22
