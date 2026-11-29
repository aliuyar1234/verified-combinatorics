import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B163
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5216 : run (FastHost.check) 5216 4 = true := by decide +kernel
private theorem hosts5220 : run (FastHost.check) 5220 4 = true := by decide +kernel
private theorem hosts5224 : run (FastHost.check) 5224 4 = true := by decide +kernel
private theorem hosts5228 : run (FastHost.check) 5228 4 = true := by decide +kernel
private theorem hosts5232 : run (FastHost.check) 5232 4 = true := by decide +kernel
private theorem hosts5236 : run (FastHost.check) 5236 4 = true := by decide +kernel
private theorem hosts5240 : run (FastHost.check) 5240 4 = true := by decide +kernel
private theorem hosts5244 : run (FastHost.check) 5244 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5216 5248 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5216) (sound hosts5220)) (join (sound hosts5224) (sound hosts5228))) (join (join (sound hosts5232) (sound hosts5236)) (join (sound hosts5240) (sound hosts5244)))) : Span (FastHost.check) 5216 5248) i lo hi
end TuranK4Minus.ClassChecks7.B163
