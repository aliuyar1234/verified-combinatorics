import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B132
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4224 : run (FastHost.check) 4224 4 = true := by decide +kernel
private theorem hosts4228 : run (FastHost.check) 4228 4 = true := by decide +kernel
private theorem hosts4232 : run (FastHost.check) 4232 4 = true := by decide +kernel
private theorem hosts4236 : run (FastHost.check) 4236 4 = true := by decide +kernel
private theorem hosts4240 : run (FastHost.check) 4240 4 = true := by decide +kernel
private theorem hosts4244 : run (FastHost.check) 4244 4 = true := by decide +kernel
private theorem hosts4248 : run (FastHost.check) 4248 4 = true := by decide +kernel
private theorem hosts4252 : run (FastHost.check) 4252 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4224 4256 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4224) (sound hosts4228)) (join (sound hosts4232) (sound hosts4236))) (join (join (sound hosts4240) (sound hosts4244)) (join (sound hosts4248) (sound hosts4252)))) : Span (FastHost.check) 4224 4256) i lo hi
end TuranK4Minus.ClassChecks7.B132
