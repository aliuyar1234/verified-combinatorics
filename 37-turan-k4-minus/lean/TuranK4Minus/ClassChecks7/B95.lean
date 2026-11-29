import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B95
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3040 : run (FastHost.check) 3040 4 = true := by decide +kernel
private theorem hosts3044 : run (FastHost.check) 3044 4 = true := by decide +kernel
private theorem hosts3048 : run (FastHost.check) 3048 4 = true := by decide +kernel
private theorem hosts3052 : run (FastHost.check) 3052 4 = true := by decide +kernel
private theorem hosts3056 : run (FastHost.check) 3056 4 = true := by decide +kernel
private theorem hosts3060 : run (FastHost.check) 3060 4 = true := by decide +kernel
private theorem hosts3064 : run (FastHost.check) 3064 4 = true := by decide +kernel
private theorem hosts3068 : run (FastHost.check) 3068 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3040 3072 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3040) (sound hosts3044)) (join (sound hosts3048) (sound hosts3052))) (join (join (sound hosts3056) (sound hosts3060)) (join (sound hosts3064) (sound hosts3068)))) : Span (FastHost.check) 3040 3072) i lo hi
end TuranK4Minus.ClassChecks7.B95
