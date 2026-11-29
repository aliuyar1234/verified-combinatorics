import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B193
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6176 : run (FastHost.check) 6176 4 = true := by decide +kernel
private theorem hosts6180 : run (FastHost.check) 6180 4 = true := by decide +kernel
private theorem hosts6184 : run (FastHost.check) 6184 4 = true := by decide +kernel
private theorem hosts6188 : run (FastHost.check) 6188 4 = true := by decide +kernel
private theorem hosts6192 : run (FastHost.check) 6192 4 = true := by decide +kernel
private theorem hosts6196 : run (FastHost.check) 6196 4 = true := by decide +kernel
private theorem hosts6200 : run (FastHost.check) 6200 4 = true := by decide +kernel
private theorem hosts6204 : run (FastHost.check) 6204 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6176 6208 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6176) (sound hosts6180)) (join (sound hosts6184) (sound hosts6188))) (join (join (sound hosts6192) (sound hosts6196)) (join (sound hosts6200) (sound hosts6204)))) : Span (FastHost.check) 6176 6208) i lo hi
end TuranK4Minus.ClassChecks7.B193
