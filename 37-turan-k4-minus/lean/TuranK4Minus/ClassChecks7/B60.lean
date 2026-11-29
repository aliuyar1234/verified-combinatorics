import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B60
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1920 : run (hostOK) 1920 4 = true := by decide +kernel
private theorem hosts1924 : run (hostOK) 1924 4 = true := by decide +kernel
private theorem hosts1928 : run (hostOK) 1928 4 = true := by decide +kernel
private theorem hosts1932 : run (hostOK) 1932 4 = true := by decide +kernel
private theorem hosts1936 : run (hostOK) 1936 4 = true := by decide +kernel
private theorem hosts1940 : run (hostOK) 1940 4 = true := by decide +kernel
private theorem hosts1944 : run (hostOK) 1944 4 = true := by decide +kernel
private theorem hosts1948 : run (hostOK) 1948 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1920 1952 := (join (join (join (sound hosts1920) (sound hosts1924)) (join (sound hosts1928) (sound hosts1932))) (join (join (sound hosts1936) (sound hosts1940)) (join (sound hosts1944) (sound hosts1948))))
end TuranK4Minus.ClassChecks7.B60
