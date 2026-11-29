import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B162
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5184 : run (FastHost.check) 5184 4 = true := by decide +kernel
private theorem hosts5188 : run (FastHost.check) 5188 4 = true := by decide +kernel
private theorem hosts5192 : run (FastHost.check) 5192 4 = true := by decide +kernel
private theorem hosts5196 : run (FastHost.check) 5196 4 = true := by decide +kernel
private theorem hosts5200 : run (FastHost.check) 5200 4 = true := by decide +kernel
private theorem hosts5204 : run (FastHost.check) 5204 4 = true := by decide +kernel
private theorem hosts5208 : run (FastHost.check) 5208 4 = true := by decide +kernel
private theorem hosts5212 : run (FastHost.check) 5212 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5184 5216 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5184) (sound hosts5188)) (join (sound hosts5192) (sound hosts5196))) (join (join (sound hosts5200) (sound hosts5204)) (join (sound hosts5208) (sound hosts5212)))) : Span (FastHost.check) 5184 5216) i lo hi
end TuranK4Minus.ClassChecks7.B162
