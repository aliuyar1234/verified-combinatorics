import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B237
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7584 : run (FastHost.check) 7584 4 = true := by decide +kernel
private theorem hosts7588 : run (FastHost.check) 7588 4 = true := by decide +kernel
private theorem hosts7592 : run (FastHost.check) 7592 4 = true := by decide +kernel
private theorem hosts7596 : run (FastHost.check) 7596 4 = true := by decide +kernel
private theorem hosts7600 : run (FastHost.check) 7600 4 = true := by decide +kernel
private theorem hosts7604 : run (FastHost.check) 7604 4 = true := by decide +kernel
private theorem hosts7608 : run (FastHost.check) 7608 4 = true := by decide +kernel
private theorem hosts7612 : run (FastHost.check) 7612 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7584 7616 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7584) (sound hosts7588)) (join (sound hosts7592) (sound hosts7596))) (join (join (sound hosts7600) (sound hosts7604)) (join (sound hosts7608) (sound hosts7612)))) : Span (FastHost.check) 7584 7616) i lo hi
end TuranK4Minus.ClassChecks7.B237
