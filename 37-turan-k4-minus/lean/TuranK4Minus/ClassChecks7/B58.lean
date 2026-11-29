import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B58
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1856 : run (hostOK) 1856 4 = true := by decide +kernel
private theorem hosts1860 : run (hostOK) 1860 4 = true := by decide +kernel
private theorem hosts1864 : run (hostOK) 1864 4 = true := by decide +kernel
private theorem hosts1868 : run (hostOK) 1868 4 = true := by decide +kernel
private theorem hosts1872 : run (hostOK) 1872 4 = true := by decide +kernel
private theorem hosts1876 : run (hostOK) 1876 4 = true := by decide +kernel
private theorem hosts1880 : run (hostOK) 1880 4 = true := by decide +kernel
private theorem hosts1884 : run (hostOK) 1884 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1856 1888 := (join (join (join (sound hosts1856) (sound hosts1860)) (join (sound hosts1864) (sound hosts1868))) (join (join (sound hosts1872) (sound hosts1876)) (join (sound hosts1880) (sound hosts1884))))
end TuranK4Minus.ClassChecks7.B58
