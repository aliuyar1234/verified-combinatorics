import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B154
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4928 : run (FastHost.check) 4928 4 = true := by decide +kernel
private theorem hosts4932 : run (FastHost.check) 4932 4 = true := by decide +kernel
private theorem hosts4936 : run (FastHost.check) 4936 4 = true := by decide +kernel
private theorem hosts4940 : run (FastHost.check) 4940 4 = true := by decide +kernel
private theorem hosts4944 : run (FastHost.check) 4944 4 = true := by decide +kernel
private theorem hosts4948 : run (FastHost.check) 4948 4 = true := by decide +kernel
private theorem hosts4952 : run (FastHost.check) 4952 4 = true := by decide +kernel
private theorem hosts4956 : run (FastHost.check) 4956 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4928 4960 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4928) (sound hosts4932)) (join (sound hosts4936) (sound hosts4940))) (join (join (sound hosts4944) (sound hosts4948)) (join (sound hosts4952) (sound hosts4956)))) : Span (FastHost.check) 4928 4960) i lo hi
end TuranK4Minus.ClassChecks7.B154
