import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B157
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5024 : run (FastHost.check) 5024 4 = true := by decide +kernel
private theorem hosts5028 : run (FastHost.check) 5028 4 = true := by decide +kernel
private theorem hosts5032 : run (FastHost.check) 5032 4 = true := by decide +kernel
private theorem hosts5036 : run (FastHost.check) 5036 4 = true := by decide +kernel
private theorem hosts5040 : run (FastHost.check) 5040 4 = true := by decide +kernel
private theorem hosts5044 : run (FastHost.check) 5044 4 = true := by decide +kernel
private theorem hosts5048 : run (FastHost.check) 5048 4 = true := by decide +kernel
private theorem hosts5052 : run (FastHost.check) 5052 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5024 5056 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5024) (sound hosts5028)) (join (sound hosts5032) (sound hosts5036))) (join (join (sound hosts5040) (sound hosts5044)) (join (sound hosts5048) (sound hosts5052)))) : Span (FastHost.check) 5024 5056) i lo hi
end TuranK4Minus.ClassChecks7.B157
