import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B25
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1600 : run (StrongHost.check) 1600 4 = true := by decide +kernel
private theorem hosts1604 : run (StrongHost.check) 1604 4 = true := by decide +kernel
private theorem hosts1608 : run (StrongHost.check) 1608 4 = true := by decide +kernel
private theorem hosts1612 : run (StrongHost.check) 1612 4 = true := by decide +kernel
private theorem hosts1616 : run (StrongHost.check) 1616 4 = true := by decide +kernel
private theorem hosts1620 : run (StrongHost.check) 1620 4 = true := by decide +kernel
private theorem hosts1624 : run (StrongHost.check) 1624 4 = true := by decide +kernel
private theorem hosts1628 : run (StrongHost.check) 1628 4 = true := by decide +kernel
private theorem hosts1632 : run (StrongHost.check) 1632 4 = true := by decide +kernel
private theorem hosts1636 : run (StrongHost.check) 1636 4 = true := by decide +kernel
private theorem hosts1640 : run (StrongHost.check) 1640 4 = true := by decide +kernel
private theorem hosts1644 : run (StrongHost.check) 1644 4 = true := by decide +kernel
private theorem hosts1648 : run (StrongHost.check) 1648 4 = true := by decide +kernel
private theorem hosts1652 : run (StrongHost.check) 1652 4 = true := by decide +kernel
private theorem hosts1656 : run (StrongHost.check) 1656 4 = true := by decide +kernel
private theorem hosts1660 : run (StrongHost.check) 1660 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1600 1664 := (join (join (join (join (sound hosts1600) (sound hosts1604)) (join (sound hosts1608) (sound hosts1612))) (join (join (sound hosts1616) (sound hosts1620)) (join (sound hosts1624) (sound hosts1628)))) (join (join (join (sound hosts1632) (sound hosts1636)) (join (sound hosts1640) (sound hosts1644))) (join (join (sound hosts1648) (sound hosts1652)) (join (sound hosts1656) (sound hosts1660)))))
end TuranK4Minus.StrongChecks7.B25
