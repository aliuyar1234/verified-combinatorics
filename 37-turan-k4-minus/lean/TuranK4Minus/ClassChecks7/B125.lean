import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B125
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4000 : run (FastHost.check) 4000 4 = true := by decide +kernel
private theorem hosts4004 : run (FastHost.check) 4004 4 = true := by decide +kernel
private theorem hosts4008 : run (FastHost.check) 4008 4 = true := by decide +kernel
private theorem hosts4012 : run (FastHost.check) 4012 4 = true := by decide +kernel
private theorem hosts4016 : run (FastHost.check) 4016 4 = true := by decide +kernel
private theorem hosts4020 : run (FastHost.check) 4020 4 = true := by decide +kernel
private theorem hosts4024 : run (FastHost.check) 4024 4 = true := by decide +kernel
private theorem hosts4028 : run (FastHost.check) 4028 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4000 4032 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4000) (sound hosts4004)) (join (sound hosts4008) (sound hosts4012))) (join (join (sound hosts4016) (sound hosts4020)) (join (sound hosts4024) (sound hosts4028)))) : Span (FastHost.check) 4000 4032) i lo hi
end TuranK4Minus.ClassChecks7.B125
