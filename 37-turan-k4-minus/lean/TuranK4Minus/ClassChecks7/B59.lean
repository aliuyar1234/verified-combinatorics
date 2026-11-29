import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B59
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1888 : run (hostOK) 1888 4 = true := by decide +kernel
private theorem hosts1892 : run (hostOK) 1892 4 = true := by decide +kernel
private theorem hosts1896 : run (hostOK) 1896 4 = true := by decide +kernel
private theorem hosts1900 : run (hostOK) 1900 4 = true := by decide +kernel
private theorem hosts1904 : run (hostOK) 1904 4 = true := by decide +kernel
private theorem hosts1908 : run (hostOK) 1908 4 = true := by decide +kernel
private theorem hosts1912 : run (hostOK) 1912 4 = true := by decide +kernel
private theorem hosts1916 : run (hostOK) 1916 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1888 1920 := (join (join (join (sound hosts1888) (sound hosts1892)) (join (sound hosts1896) (sound hosts1900))) (join (join (sound hosts1904) (sound hosts1908)) (join (sound hosts1912) (sound hosts1916))))
end TuranK4Minus.ClassChecks7.B59
