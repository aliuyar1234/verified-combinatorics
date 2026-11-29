import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B28
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts896 : run (hostOK) 896 4 = true := by decide +kernel
private theorem hosts900 : run (hostOK) 900 4 = true := by decide +kernel
private theorem hosts904 : run (hostOK) 904 4 = true := by decide +kernel
private theorem hosts908 : run (hostOK) 908 4 = true := by decide +kernel
private theorem hosts912 : run (hostOK) 912 4 = true := by decide +kernel
private theorem hosts916 : run (hostOK) 916 4 = true := by decide +kernel
private theorem hosts920 : run (hostOK) 920 4 = true := by decide +kernel
private theorem hosts924 : run (hostOK) 924 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 896 928 := (join (join (join (sound hosts896) (sound hosts900)) (join (sound hosts904) (sound hosts908))) (join (join (sound hosts912) (sound hosts916)) (join (sound hosts920) (sound hosts924))))
end TuranK4Minus.ClassChecks7.B28
