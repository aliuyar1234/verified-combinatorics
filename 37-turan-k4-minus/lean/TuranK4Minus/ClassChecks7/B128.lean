import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B128
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4096 : run (FastHost.check) 4096 4 = true := by decide +kernel
private theorem hosts4100 : run (FastHost.check) 4100 4 = true := by decide +kernel
private theorem hosts4104 : run (FastHost.check) 4104 4 = true := by decide +kernel
private theorem hosts4108 : run (FastHost.check) 4108 4 = true := by decide +kernel
private theorem hosts4112 : run (FastHost.check) 4112 4 = true := by decide +kernel
private theorem hosts4116 : run (FastHost.check) 4116 4 = true := by decide +kernel
private theorem hosts4120 : run (FastHost.check) 4120 4 = true := by decide +kernel
private theorem hosts4124 : run (FastHost.check) 4124 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4096 4128 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4096) (sound hosts4100)) (join (sound hosts4104) (sound hosts4108))) (join (join (sound hosts4112) (sound hosts4116)) (join (sound hosts4120) (sound hosts4124)))) : Span (FastHost.check) 4096 4128) i lo hi
end TuranK4Minus.ClassChecks7.B128
