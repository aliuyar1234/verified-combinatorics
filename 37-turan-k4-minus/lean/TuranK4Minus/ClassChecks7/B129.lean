import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B129
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4128 : run (FastHost.check) 4128 4 = true := by decide +kernel
private theorem hosts4132 : run (FastHost.check) 4132 4 = true := by decide +kernel
private theorem hosts4136 : run (FastHost.check) 4136 4 = true := by decide +kernel
private theorem hosts4140 : run (FastHost.check) 4140 4 = true := by decide +kernel
private theorem hosts4144 : run (FastHost.check) 4144 4 = true := by decide +kernel
private theorem hosts4148 : run (FastHost.check) 4148 4 = true := by decide +kernel
private theorem hosts4152 : run (FastHost.check) 4152 4 = true := by decide +kernel
private theorem hosts4156 : run (FastHost.check) 4156 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4128 4160 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4128) (sound hosts4132)) (join (sound hosts4136) (sound hosts4140))) (join (join (sound hosts4144) (sound hosts4148)) (join (sound hosts4152) (sound hosts4156)))) : Span (FastHost.check) 4128 4160) i lo hi
end TuranK4Minus.ClassChecks7.B129
