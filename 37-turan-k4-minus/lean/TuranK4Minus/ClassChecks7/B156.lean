import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B156
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4992 : run (FastHost.check) 4992 4 = true := by decide +kernel
private theorem hosts4996 : run (FastHost.check) 4996 4 = true := by decide +kernel
private theorem hosts5000 : run (FastHost.check) 5000 4 = true := by decide +kernel
private theorem hosts5004 : run (FastHost.check) 5004 4 = true := by decide +kernel
private theorem hosts5008 : run (FastHost.check) 5008 4 = true := by decide +kernel
private theorem hosts5012 : run (FastHost.check) 5012 4 = true := by decide +kernel
private theorem hosts5016 : run (FastHost.check) 5016 4 = true := by decide +kernel
private theorem hosts5020 : run (FastHost.check) 5020 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4992 5024 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4992) (sound hosts4996)) (join (sound hosts5000) (sound hosts5004))) (join (join (sound hosts5008) (sound hosts5012)) (join (sound hosts5016) (sound hosts5020)))) : Span (FastHost.check) 4992 5024) i lo hi
end TuranK4Minus.ClassChecks7.B156
