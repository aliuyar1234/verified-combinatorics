import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B136
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4352 : run (FastHost.check) 4352 4 = true := by decide +kernel
private theorem hosts4356 : run (FastHost.check) 4356 4 = true := by decide +kernel
private theorem hosts4360 : run (FastHost.check) 4360 4 = true := by decide +kernel
private theorem hosts4364 : run (FastHost.check) 4364 4 = true := by decide +kernel
private theorem hosts4368 : run (FastHost.check) 4368 4 = true := by decide +kernel
private theorem hosts4372 : run (FastHost.check) 4372 4 = true := by decide +kernel
private theorem hosts4376 : run (FastHost.check) 4376 4 = true := by decide +kernel
private theorem hosts4380 : run (FastHost.check) 4380 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4352 4384 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4352) (sound hosts4356)) (join (sound hosts4360) (sound hosts4364))) (join (join (sound hosts4368) (sound hosts4372)) (join (sound hosts4376) (sound hosts4380)))) : Span (FastHost.check) 4352 4384) i lo hi
end TuranK4Minus.ClassChecks7.B136
