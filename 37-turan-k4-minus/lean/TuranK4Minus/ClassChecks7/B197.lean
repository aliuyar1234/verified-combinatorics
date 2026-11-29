import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B197
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6304 : run (FastHost.check) 6304 4 = true := by decide +kernel
private theorem hosts6308 : run (FastHost.check) 6308 4 = true := by decide +kernel
private theorem hosts6312 : run (FastHost.check) 6312 4 = true := by decide +kernel
private theorem hosts6316 : run (FastHost.check) 6316 4 = true := by decide +kernel
private theorem hosts6320 : run (FastHost.check) 6320 4 = true := by decide +kernel
private theorem hosts6324 : run (FastHost.check) 6324 4 = true := by decide +kernel
private theorem hosts6328 : run (FastHost.check) 6328 4 = true := by decide +kernel
private theorem hosts6332 : run (FastHost.check) 6332 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6304 6336 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6304) (sound hosts6308)) (join (sound hosts6312) (sound hosts6316))) (join (join (sound hosts6320) (sound hosts6324)) (join (sound hosts6328) (sound hosts6332)))) : Span (FastHost.check) 6304 6336) i lo hi
end TuranK4Minus.ClassChecks7.B197
