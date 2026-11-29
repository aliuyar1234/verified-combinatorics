import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B27
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1728 : run (StrongHost.check) 1728 4 = true := by decide +kernel
private theorem hosts1732 : run (StrongHost.check) 1732 4 = true := by decide +kernel
private theorem hosts1736 : run (StrongHost.check) 1736 4 = true := by decide +kernel
private theorem hosts1740 : run (StrongHost.check) 1740 4 = true := by decide +kernel
private theorem hosts1744 : run (StrongHost.check) 1744 4 = true := by decide +kernel
private theorem hosts1748 : run (StrongHost.check) 1748 4 = true := by decide +kernel
private theorem hosts1752 : run (StrongHost.check) 1752 4 = true := by decide +kernel
private theorem hosts1756 : run (StrongHost.check) 1756 4 = true := by decide +kernel
private theorem hosts1760 : run (StrongHost.check) 1760 4 = true := by decide +kernel
private theorem hosts1764 : run (StrongHost.check) 1764 4 = true := by decide +kernel
private theorem hosts1768 : run (StrongHost.check) 1768 4 = true := by decide +kernel
private theorem hosts1772 : run (StrongHost.check) 1772 4 = true := by decide +kernel
private theorem hosts1776 : run (StrongHost.check) 1776 4 = true := by decide +kernel
private theorem hosts1780 : run (StrongHost.check) 1780 4 = true := by decide +kernel
private theorem hosts1784 : run (StrongHost.check) 1784 4 = true := by decide +kernel
private theorem hosts1788 : run (StrongHost.check) 1788 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1728 1792 := (join (join (join (join (sound hosts1728) (sound hosts1732)) (join (sound hosts1736) (sound hosts1740))) (join (join (sound hosts1744) (sound hosts1748)) (join (sound hosts1752) (sound hosts1756)))) (join (join (join (sound hosts1760) (sound hosts1764)) (join (sound hosts1768) (sound hosts1772))) (join (join (sound hosts1776) (sound hosts1780)) (join (sound hosts1784) (sound hosts1788)))))
end TuranK4Minus.StrongChecks7.B27
