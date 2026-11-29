import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B63
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2016 : run (hostOK) 2016 4 = true := by decide +kernel
private theorem hosts2020 : run (hostOK) 2020 4 = true := by decide +kernel
private theorem hosts2024 : run (hostOK) 2024 4 = true := by decide +kernel
private theorem hosts2028 : run (hostOK) 2028 4 = true := by decide +kernel
private theorem hosts2032 : run (hostOK) 2032 4 = true := by decide +kernel
private theorem hosts2036 : run (hostOK) 2036 4 = true := by decide +kernel
private theorem hosts2040 : run (hostOK) 2040 4 = true := by decide +kernel
private theorem hosts2044 : run (hostOK) 2044 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2016 2048 := (join (join (join (sound hosts2016) (sound hosts2020)) (join (sound hosts2024) (sound hosts2028))) (join (join (sound hosts2032) (sound hosts2036)) (join (sound hosts2040) (sound hosts2044))))
end TuranK4Minus.ClassChecks7.B63
