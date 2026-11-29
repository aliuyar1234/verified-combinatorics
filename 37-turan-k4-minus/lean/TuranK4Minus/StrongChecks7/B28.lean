import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B28
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1792 : run (StrongHost.check) 1792 4 = true := by decide +kernel
private theorem hosts1796 : run (StrongHost.check) 1796 4 = true := by decide +kernel
private theorem hosts1800 : run (StrongHost.check) 1800 4 = true := by decide +kernel
private theorem hosts1804 : run (StrongHost.check) 1804 4 = true := by decide +kernel
private theorem hosts1808 : run (StrongHost.check) 1808 4 = true := by decide +kernel
private theorem hosts1812 : run (StrongHost.check) 1812 4 = true := by decide +kernel
private theorem hosts1816 : run (StrongHost.check) 1816 4 = true := by decide +kernel
private theorem hosts1820 : run (StrongHost.check) 1820 4 = true := by decide +kernel
private theorem hosts1824 : run (StrongHost.check) 1824 4 = true := by decide +kernel
private theorem hosts1828 : run (StrongHost.check) 1828 4 = true := by decide +kernel
private theorem hosts1832 : run (StrongHost.check) 1832 4 = true := by decide +kernel
private theorem hosts1836 : run (StrongHost.check) 1836 4 = true := by decide +kernel
private theorem hosts1840 : run (StrongHost.check) 1840 4 = true := by decide +kernel
private theorem hosts1844 : run (StrongHost.check) 1844 4 = true := by decide +kernel
private theorem hosts1848 : run (StrongHost.check) 1848 4 = true := by decide +kernel
private theorem hosts1852 : run (StrongHost.check) 1852 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1792 1856 := (join (join (join (join (sound hosts1792) (sound hosts1796)) (join (sound hosts1800) (sound hosts1804))) (join (join (sound hosts1808) (sound hosts1812)) (join (sound hosts1816) (sound hosts1820)))) (join (join (join (sound hosts1824) (sound hosts1828)) (join (sound hosts1832) (sound hosts1836))) (join (join (sound hosts1840) (sound hosts1844)) (join (sound hosts1848) (sound hosts1852)))))
end TuranK4Minus.StrongChecks7.B28
