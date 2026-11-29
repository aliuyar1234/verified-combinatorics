import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B30
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts960 : run (hostOK) 960 4 = true := by decide +kernel
private theorem hosts964 : run (hostOK) 964 4 = true := by decide +kernel
private theorem hosts968 : run (hostOK) 968 4 = true := by decide +kernel
private theorem hosts972 : run (hostOK) 972 4 = true := by decide +kernel
private theorem hosts976 : run (hostOK) 976 4 = true := by decide +kernel
private theorem hosts980 : run (hostOK) 980 4 = true := by decide +kernel
private theorem hosts984 : run (hostOK) 984 4 = true := by decide +kernel
private theorem hosts988 : run (hostOK) 988 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 960 992 := (join (join (join (sound hosts960) (sound hosts964)) (join (sound hosts968) (sound hosts972))) (join (join (sound hosts976) (sound hosts980)) (join (sound hosts984) (sound hosts988))))
end TuranK4Minus.ClassChecks7.B30
