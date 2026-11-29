import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B93
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2976 : run (FastHost.check) 2976 4 = true := by decide +kernel
private theorem hosts2980 : run (FastHost.check) 2980 4 = true := by decide +kernel
private theorem hosts2984 : run (FastHost.check) 2984 4 = true := by decide +kernel
private theorem hosts2988 : run (FastHost.check) 2988 4 = true := by decide +kernel
private theorem hosts2992 : run (FastHost.check) 2992 4 = true := by decide +kernel
private theorem hosts2996 : run (FastHost.check) 2996 4 = true := by decide +kernel
private theorem hosts3000 : run (FastHost.check) 3000 4 = true := by decide +kernel
private theorem hosts3004 : run (FastHost.check) 3004 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2976 3008 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2976) (sound hosts2980)) (join (sound hosts2984) (sound hosts2988))) (join (join (sound hosts2992) (sound hosts2996)) (join (sound hosts3000) (sound hosts3004)))) : Span (FastHost.check) 2976 3008) i lo hi
end TuranK4Minus.ClassChecks7.B93
