import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B233
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7456 : run (FastHost.check) 7456 4 = true := by decide +kernel
private theorem hosts7460 : run (FastHost.check) 7460 4 = true := by decide +kernel
private theorem hosts7464 : run (FastHost.check) 7464 4 = true := by decide +kernel
private theorem hosts7468 : run (FastHost.check) 7468 4 = true := by decide +kernel
private theorem hosts7472 : run (FastHost.check) 7472 4 = true := by decide +kernel
private theorem hosts7476 : run (FastHost.check) 7476 4 = true := by decide +kernel
private theorem hosts7480 : run (FastHost.check) 7480 4 = true := by decide +kernel
private theorem hosts7484 : run (FastHost.check) 7484 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7456 7488 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7456) (sound hosts7460)) (join (sound hosts7464) (sound hosts7468))) (join (join (sound hosts7472) (sound hosts7476)) (join (sound hosts7480) (sound hosts7484)))) : Span (FastHost.check) 7456 7488) i lo hi
end TuranK4Minus.ClassChecks7.B233
