import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B29
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1856 : run (StrongHost.check) 1856 4 = true := by decide +kernel
private theorem hosts1860 : run (StrongHost.check) 1860 4 = true := by decide +kernel
private theorem hosts1864 : run (StrongHost.check) 1864 4 = true := by decide +kernel
private theorem hosts1868 : run (StrongHost.check) 1868 4 = true := by decide +kernel
private theorem hosts1872 : run (StrongHost.check) 1872 4 = true := by decide +kernel
private theorem hosts1876 : run (StrongHost.check) 1876 4 = true := by decide +kernel
private theorem hosts1880 : run (StrongHost.check) 1880 4 = true := by decide +kernel
private theorem hosts1884 : run (StrongHost.check) 1884 4 = true := by decide +kernel
private theorem hosts1888 : run (StrongHost.check) 1888 4 = true := by decide +kernel
private theorem hosts1892 : run (StrongHost.check) 1892 4 = true := by decide +kernel
private theorem hosts1896 : run (StrongHost.check) 1896 4 = true := by decide +kernel
private theorem hosts1900 : run (StrongHost.check) 1900 4 = true := by decide +kernel
private theorem hosts1904 : run (StrongHost.check) 1904 4 = true := by decide +kernel
private theorem hosts1908 : run (StrongHost.check) 1908 4 = true := by decide +kernel
private theorem hosts1912 : run (StrongHost.check) 1912 4 = true := by decide +kernel
private theorem hosts1916 : run (StrongHost.check) 1916 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1856 1920 := (join (join (join (join (sound hosts1856) (sound hosts1860)) (join (sound hosts1864) (sound hosts1868))) (join (join (sound hosts1872) (sound hosts1876)) (join (sound hosts1880) (sound hosts1884)))) (join (join (join (sound hosts1888) (sound hosts1892)) (join (sound hosts1896) (sound hosts1900))) (join (join (sound hosts1904) (sound hosts1908)) (join (sound hosts1912) (sound hosts1916)))))
end TuranK4Minus.StrongChecks7.B29
