import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B217
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6944 : run (FastHost.check) 6944 4 = true := by decide +kernel
private theorem hosts6948 : run (FastHost.check) 6948 4 = true := by decide +kernel
private theorem hosts6952 : run (FastHost.check) 6952 4 = true := by decide +kernel
private theorem hosts6956 : run (FastHost.check) 6956 4 = true := by decide +kernel
private theorem hosts6960 : run (FastHost.check) 6960 4 = true := by decide +kernel
private theorem hosts6964 : run (FastHost.check) 6964 4 = true := by decide +kernel
private theorem hosts6968 : run (FastHost.check) 6968 4 = true := by decide +kernel
private theorem hosts6972 : run (FastHost.check) 6972 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6944 6976 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6944) (sound hosts6948)) (join (sound hosts6952) (sound hosts6956))) (join (join (sound hosts6960) (sound hosts6964)) (join (sound hosts6968) (sound hosts6972)))) : Span (FastHost.check) 6944 6976) i lo hi
end TuranK4Minus.ClassChecks7.B217
