import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B161
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5152 : run (FastHost.check) 5152 4 = true := by decide +kernel
private theorem hosts5156 : run (FastHost.check) 5156 4 = true := by decide +kernel
private theorem hosts5160 : run (FastHost.check) 5160 4 = true := by decide +kernel
private theorem hosts5164 : run (FastHost.check) 5164 4 = true := by decide +kernel
private theorem hosts5168 : run (FastHost.check) 5168 4 = true := by decide +kernel
private theorem hosts5172 : run (FastHost.check) 5172 4 = true := by decide +kernel
private theorem hosts5176 : run (FastHost.check) 5176 4 = true := by decide +kernel
private theorem hosts5180 : run (FastHost.check) 5180 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5152 5184 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5152) (sound hosts5156)) (join (sound hosts5160) (sound hosts5164))) (join (join (sound hosts5168) (sound hosts5172)) (join (sound hosts5176) (sound hosts5180)))) : Span (FastHost.check) 5152 5184) i lo hi
end TuranK4Minus.ClassChecks7.B161
