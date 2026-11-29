import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B124
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3968 : run (FastHost.check) 3968 4 = true := by decide +kernel
private theorem hosts3972 : run (FastHost.check) 3972 4 = true := by decide +kernel
private theorem hosts3976 : run (FastHost.check) 3976 4 = true := by decide +kernel
private theorem hosts3980 : run (FastHost.check) 3980 4 = true := by decide +kernel
private theorem hosts3984 : run (FastHost.check) 3984 4 = true := by decide +kernel
private theorem hosts3988 : run (FastHost.check) 3988 4 = true := by decide +kernel
private theorem hosts3992 : run (FastHost.check) 3992 4 = true := by decide +kernel
private theorem hosts3996 : run (FastHost.check) 3996 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3968 4000 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3968) (sound hosts3972)) (join (sound hosts3976) (sound hosts3980))) (join (join (sound hosts3984) (sound hosts3988)) (join (sound hosts3992) (sound hosts3996)))) : Span (FastHost.check) 3968 4000) i lo hi
end TuranK4Minus.ClassChecks7.B124
