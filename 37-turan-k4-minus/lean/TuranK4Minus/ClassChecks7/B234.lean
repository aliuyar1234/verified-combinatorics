import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B234
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7488 : run (FastHost.check) 7488 4 = true := by decide +kernel
private theorem hosts7492 : run (FastHost.check) 7492 4 = true := by decide +kernel
private theorem hosts7496 : run (FastHost.check) 7496 4 = true := by decide +kernel
private theorem hosts7500 : run (FastHost.check) 7500 4 = true := by decide +kernel
private theorem hosts7504 : run (FastHost.check) 7504 4 = true := by decide +kernel
private theorem hosts7508 : run (FastHost.check) 7508 4 = true := by decide +kernel
private theorem hosts7512 : run (FastHost.check) 7512 4 = true := by decide +kernel
private theorem hosts7516 : run (FastHost.check) 7516 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7488 7520 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7488) (sound hosts7492)) (join (sound hosts7496) (sound hosts7500))) (join (join (sound hosts7504) (sound hosts7508)) (join (sound hosts7512) (sound hosts7516)))) : Span (FastHost.check) 7488 7520) i lo hi
end TuranK4Minus.ClassChecks7.B234
