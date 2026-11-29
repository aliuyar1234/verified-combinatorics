import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B29
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts928 : run (hostOK) 928 4 = true := by decide +kernel
private theorem hosts932 : run (hostOK) 932 4 = true := by decide +kernel
private theorem hosts936 : run (hostOK) 936 4 = true := by decide +kernel
private theorem hosts940 : run (hostOK) 940 4 = true := by decide +kernel
private theorem hosts944 : run (hostOK) 944 4 = true := by decide +kernel
private theorem hosts948 : run (hostOK) 948 4 = true := by decide +kernel
private theorem hosts952 : run (hostOK) 952 4 = true := by decide +kernel
private theorem hosts956 : run (hostOK) 956 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 928 960 := (join (join (join (sound hosts928) (sound hosts932)) (join (sound hosts936) (sound hosts940))) (join (join (sound hosts944) (sound hosts948)) (join (sound hosts952) (sound hosts956))))
end TuranK4Minus.ClassChecks7.B29
