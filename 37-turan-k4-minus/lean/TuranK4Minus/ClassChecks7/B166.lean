import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B166
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5312 : run (FastHost.check) 5312 4 = true := by decide +kernel
private theorem hosts5316 : run (FastHost.check) 5316 4 = true := by decide +kernel
private theorem hosts5320 : run (FastHost.check) 5320 4 = true := by decide +kernel
private theorem hosts5324 : run (FastHost.check) 5324 4 = true := by decide +kernel
private theorem hosts5328 : run (FastHost.check) 5328 4 = true := by decide +kernel
private theorem hosts5332 : run (FastHost.check) 5332 4 = true := by decide +kernel
private theorem hosts5336 : run (FastHost.check) 5336 4 = true := by decide +kernel
private theorem hosts5340 : run (FastHost.check) 5340 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5312 5344 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5312) (sound hosts5316)) (join (sound hosts5320) (sound hosts5324))) (join (join (sound hosts5328) (sound hosts5332)) (join (sound hosts5336) (sound hosts5340)))) : Span (FastHost.check) 5312 5344) i lo hi
end TuranK4Minus.ClassChecks7.B166
