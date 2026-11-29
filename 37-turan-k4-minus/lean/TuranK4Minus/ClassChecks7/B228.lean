import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B228
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7296 : run (FastHost.check) 7296 4 = true := by decide +kernel
private theorem hosts7300 : run (FastHost.check) 7300 4 = true := by decide +kernel
private theorem hosts7304 : run (FastHost.check) 7304 4 = true := by decide +kernel
private theorem hosts7308 : run (FastHost.check) 7308 4 = true := by decide +kernel
private theorem hosts7312 : run (FastHost.check) 7312 4 = true := by decide +kernel
private theorem hosts7316 : run (FastHost.check) 7316 4 = true := by decide +kernel
private theorem hosts7320 : run (FastHost.check) 7320 4 = true := by decide +kernel
private theorem hosts7324 : run (FastHost.check) 7324 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7296 7328 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7296) (sound hosts7300)) (join (sound hosts7304) (sound hosts7308))) (join (join (sound hosts7312) (sound hosts7316)) (join (sound hosts7320) (sound hosts7324)))) : Span (FastHost.check) 7296 7328) i lo hi
end TuranK4Minus.ClassChecks7.B228
