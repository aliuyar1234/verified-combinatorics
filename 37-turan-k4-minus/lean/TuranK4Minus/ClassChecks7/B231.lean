import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B231
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7392 : run (FastHost.check) 7392 4 = true := by decide +kernel
private theorem hosts7396 : run (FastHost.check) 7396 4 = true := by decide +kernel
private theorem hosts7400 : run (FastHost.check) 7400 4 = true := by decide +kernel
private theorem hosts7404 : run (FastHost.check) 7404 4 = true := by decide +kernel
private theorem hosts7408 : run (FastHost.check) 7408 4 = true := by decide +kernel
private theorem hosts7412 : run (FastHost.check) 7412 4 = true := by decide +kernel
private theorem hosts7416 : run (FastHost.check) 7416 4 = true := by decide +kernel
private theorem hosts7420 : run (FastHost.check) 7420 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7392 7424 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7392) (sound hosts7396)) (join (sound hosts7400) (sound hosts7404))) (join (join (sound hosts7408) (sound hosts7412)) (join (sound hosts7416) (sound hosts7420)))) : Span (FastHost.check) 7392 7424) i lo hi
end TuranK4Minus.ClassChecks7.B231
