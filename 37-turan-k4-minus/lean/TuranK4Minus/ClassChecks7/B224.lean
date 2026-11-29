import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B224
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7168 : run (FastHost.check) 7168 4 = true := by decide +kernel
private theorem hosts7172 : run (FastHost.check) 7172 4 = true := by decide +kernel
private theorem hosts7176 : run (FastHost.check) 7176 4 = true := by decide +kernel
private theorem hosts7180 : run (FastHost.check) 7180 4 = true := by decide +kernel
private theorem hosts7184 : run (FastHost.check) 7184 4 = true := by decide +kernel
private theorem hosts7188 : run (FastHost.check) 7188 4 = true := by decide +kernel
private theorem hosts7192 : run (FastHost.check) 7192 4 = true := by decide +kernel
private theorem hosts7196 : run (FastHost.check) 7196 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7168 7200 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7168) (sound hosts7172)) (join (sound hosts7176) (sound hosts7180))) (join (join (sound hosts7184) (sound hosts7188)) (join (sound hosts7192) (sound hosts7196)))) : Span (FastHost.check) 7168 7200) i lo hi
end TuranK4Minus.ClassChecks7.B224
