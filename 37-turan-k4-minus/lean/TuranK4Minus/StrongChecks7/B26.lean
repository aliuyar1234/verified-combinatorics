import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B26
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1664 : run (StrongHost.check) 1664 4 = true := by decide +kernel
private theorem hosts1668 : run (StrongHost.check) 1668 4 = true := by decide +kernel
private theorem hosts1672 : run (StrongHost.check) 1672 4 = true := by decide +kernel
private theorem hosts1676 : run (StrongHost.check) 1676 4 = true := by decide +kernel
private theorem hosts1680 : run (StrongHost.check) 1680 4 = true := by decide +kernel
private theorem hosts1684 : run (StrongHost.check) 1684 4 = true := by decide +kernel
private theorem hosts1688 : run (StrongHost.check) 1688 4 = true := by decide +kernel
private theorem hosts1692 : run (StrongHost.check) 1692 4 = true := by decide +kernel
private theorem hosts1696 : run (StrongHost.check) 1696 4 = true := by decide +kernel
private theorem hosts1700 : run (StrongHost.check) 1700 4 = true := by decide +kernel
private theorem hosts1704 : run (StrongHost.check) 1704 4 = true := by decide +kernel
private theorem hosts1708 : run (StrongHost.check) 1708 4 = true := by decide +kernel
private theorem hosts1712 : run (StrongHost.check) 1712 4 = true := by decide +kernel
private theorem hosts1716 : run (StrongHost.check) 1716 4 = true := by decide +kernel
private theorem hosts1720 : run (StrongHost.check) 1720 4 = true := by decide +kernel
private theorem hosts1724 : run (StrongHost.check) 1724 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1664 1728 := (join (join (join (join (sound hosts1664) (sound hosts1668)) (join (sound hosts1672) (sound hosts1676))) (join (join (sound hosts1680) (sound hosts1684)) (join (sound hosts1688) (sound hosts1692)))) (join (join (join (sound hosts1696) (sound hosts1700)) (join (sound hosts1704) (sound hosts1708))) (join (join (sound hosts1712) (sound hosts1716)) (join (sound hosts1720) (sound hosts1724)))))
end TuranK4Minus.StrongChecks7.B26
