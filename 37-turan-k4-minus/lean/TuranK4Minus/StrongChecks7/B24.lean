import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B24
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1536 : run (StrongHost.check) 1536 4 = true := by decide +kernel
private theorem hosts1540 : run (StrongHost.check) 1540 4 = true := by decide +kernel
private theorem hosts1544 : run (StrongHost.check) 1544 4 = true := by decide +kernel
private theorem hosts1548 : run (StrongHost.check) 1548 4 = true := by decide +kernel
private theorem hosts1552 : run (StrongHost.check) 1552 4 = true := by decide +kernel
private theorem hosts1556 : run (StrongHost.check) 1556 4 = true := by decide +kernel
private theorem hosts1560 : run (StrongHost.check) 1560 4 = true := by decide +kernel
private theorem hosts1564 : run (StrongHost.check) 1564 4 = true := by decide +kernel
private theorem hosts1568 : run (StrongHost.check) 1568 4 = true := by decide +kernel
private theorem hosts1572 : run (StrongHost.check) 1572 4 = true := by decide +kernel
private theorem hosts1576 : run (StrongHost.check) 1576 4 = true := by decide +kernel
private theorem hosts1580 : run (StrongHost.check) 1580 4 = true := by decide +kernel
private theorem hosts1584 : run (StrongHost.check) 1584 4 = true := by decide +kernel
private theorem hosts1588 : run (StrongHost.check) 1588 4 = true := by decide +kernel
private theorem hosts1592 : run (StrongHost.check) 1592 4 = true := by decide +kernel
private theorem hosts1596 : run (StrongHost.check) 1596 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1536 1600 := (join (join (join (join (sound hosts1536) (sound hosts1540)) (join (sound hosts1544) (sound hosts1548))) (join (join (sound hosts1552) (sound hosts1556)) (join (sound hosts1560) (sound hosts1564)))) (join (join (join (sound hosts1568) (sound hosts1572)) (join (sound hosts1576) (sound hosts1580))) (join (join (sound hosts1584) (sound hosts1588)) (join (sound hosts1592) (sound hosts1596)))))
end TuranK4Minus.StrongChecks7.B24
