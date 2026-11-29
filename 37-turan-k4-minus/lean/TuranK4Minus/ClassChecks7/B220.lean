import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B220
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7040 : run (FastHost.check) 7040 4 = true := by decide +kernel
private theorem hosts7044 : run (FastHost.check) 7044 4 = true := by decide +kernel
private theorem hosts7048 : run (FastHost.check) 7048 4 = true := by decide +kernel
private theorem hosts7052 : run (FastHost.check) 7052 4 = true := by decide +kernel
private theorem hosts7056 : run (FastHost.check) 7056 4 = true := by decide +kernel
private theorem hosts7060 : run (FastHost.check) 7060 4 = true := by decide +kernel
private theorem hosts7064 : run (FastHost.check) 7064 4 = true := by decide +kernel
private theorem hosts7068 : run (FastHost.check) 7068 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7040 7072 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7040) (sound hosts7044)) (join (sound hosts7048) (sound hosts7052))) (join (join (sound hosts7056) (sound hosts7060)) (join (sound hosts7064) (sound hosts7068)))) : Span (FastHost.check) 7040 7072) i lo hi
end TuranK4Minus.ClassChecks7.B220
