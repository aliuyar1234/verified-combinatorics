import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B188
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6016 : run (FastHost.check) 6016 4 = true := by decide +kernel
private theorem hosts6020 : run (FastHost.check) 6020 4 = true := by decide +kernel
private theorem hosts6024 : run (FastHost.check) 6024 4 = true := by decide +kernel
private theorem hosts6028 : run (FastHost.check) 6028 4 = true := by decide +kernel
private theorem hosts6032 : run (FastHost.check) 6032 4 = true := by decide +kernel
private theorem hosts6036 : run (FastHost.check) 6036 4 = true := by decide +kernel
private theorem hosts6040 : run (FastHost.check) 6040 4 = true := by decide +kernel
private theorem hosts6044 : run (FastHost.check) 6044 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6016 6048 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6016) (sound hosts6020)) (join (sound hosts6024) (sound hosts6028))) (join (join (sound hosts6032) (sound hosts6036)) (join (sound hosts6040) (sound hosts6044)))) : Span (FastHost.check) 6016 6048) i lo hi
end TuranK4Minus.ClassChecks7.B188
