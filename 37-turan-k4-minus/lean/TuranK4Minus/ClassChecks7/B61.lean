import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B61
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1952 : run (hostOK) 1952 4 = true := by decide +kernel
private theorem hosts1956 : run (hostOK) 1956 4 = true := by decide +kernel
private theorem hosts1960 : run (hostOK) 1960 4 = true := by decide +kernel
private theorem hosts1964 : run (hostOK) 1964 4 = true := by decide +kernel
private theorem hosts1968 : run (hostOK) 1968 4 = true := by decide +kernel
private theorem hosts1972 : run (hostOK) 1972 4 = true := by decide +kernel
private theorem hosts1976 : run (hostOK) 1976 4 = true := by decide +kernel
private theorem hosts1980 : run (hostOK) 1980 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1952 1984 := (join (join (join (sound hosts1952) (sound hosts1956)) (join (sound hosts1960) (sound hosts1964))) (join (join (sound hosts1968) (sound hosts1972)) (join (sound hosts1976) (sound hosts1980))))
end TuranK4Minus.ClassChecks7.B61
