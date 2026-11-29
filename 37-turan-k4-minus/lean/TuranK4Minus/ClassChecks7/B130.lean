import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B130
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4160 : run (FastHost.check) 4160 4 = true := by decide +kernel
private theorem hosts4164 : run (FastHost.check) 4164 4 = true := by decide +kernel
private theorem hosts4168 : run (FastHost.check) 4168 4 = true := by decide +kernel
private theorem hosts4172 : run (FastHost.check) 4172 4 = true := by decide +kernel
private theorem hosts4176 : run (FastHost.check) 4176 4 = true := by decide +kernel
private theorem hosts4180 : run (FastHost.check) 4180 4 = true := by decide +kernel
private theorem hosts4184 : run (FastHost.check) 4184 4 = true := by decide +kernel
private theorem hosts4188 : run (FastHost.check) 4188 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4160 4192 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4160) (sound hosts4164)) (join (sound hosts4168) (sound hosts4172))) (join (join (sound hosts4176) (sound hosts4180)) (join (sound hosts4184) (sound hosts4188)))) : Span (FastHost.check) 4160 4192) i lo hi
end TuranK4Minus.ClassChecks7.B130
