import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B158
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5056 : run (FastHost.check) 5056 4 = true := by decide +kernel
private theorem hosts5060 : run (FastHost.check) 5060 4 = true := by decide +kernel
private theorem hosts5064 : run (FastHost.check) 5064 4 = true := by decide +kernel
private theorem hosts5068 : run (FastHost.check) 5068 4 = true := by decide +kernel
private theorem hosts5072 : run (FastHost.check) 5072 4 = true := by decide +kernel
private theorem hosts5076 : run (FastHost.check) 5076 4 = true := by decide +kernel
private theorem hosts5080 : run (FastHost.check) 5080 4 = true := by decide +kernel
private theorem hosts5084 : run (FastHost.check) 5084 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5056 5088 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5056) (sound hosts5060)) (join (sound hosts5064) (sound hosts5068))) (join (join (sound hosts5072) (sound hosts5076)) (join (sound hosts5080) (sound hosts5084)))) : Span (FastHost.check) 5056 5088) i lo hi
end TuranK4Minus.ClassChecks7.B158
