import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B155
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4960 : run (FastHost.check) 4960 4 = true := by decide +kernel
private theorem hosts4964 : run (FastHost.check) 4964 4 = true := by decide +kernel
private theorem hosts4968 : run (FastHost.check) 4968 4 = true := by decide +kernel
private theorem hosts4972 : run (FastHost.check) 4972 4 = true := by decide +kernel
private theorem hosts4976 : run (FastHost.check) 4976 4 = true := by decide +kernel
private theorem hosts4980 : run (FastHost.check) 4980 4 = true := by decide +kernel
private theorem hosts4984 : run (FastHost.check) 4984 4 = true := by decide +kernel
private theorem hosts4988 : run (FastHost.check) 4988 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4960 4992 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4960) (sound hosts4964)) (join (sound hosts4968) (sound hosts4972))) (join (join (sound hosts4976) (sound hosts4980)) (join (sound hosts4984) (sound hosts4988)))) : Span (FastHost.check) 4960 4992) i lo hi
end TuranK4Minus.ClassChecks7.B155
