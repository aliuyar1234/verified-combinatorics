import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B186
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5952 : run (FastHost.check) 5952 4 = true := by decide +kernel
private theorem hosts5956 : run (FastHost.check) 5956 4 = true := by decide +kernel
private theorem hosts5960 : run (FastHost.check) 5960 4 = true := by decide +kernel
private theorem hosts5964 : run (FastHost.check) 5964 4 = true := by decide +kernel
private theorem hosts5968 : run (FastHost.check) 5968 4 = true := by decide +kernel
private theorem hosts5972 : run (FastHost.check) 5972 4 = true := by decide +kernel
private theorem hosts5976 : run (FastHost.check) 5976 4 = true := by decide +kernel
private theorem hosts5980 : run (FastHost.check) 5980 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5952 5984 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5952) (sound hosts5956)) (join (sound hosts5960) (sound hosts5964))) (join (join (sound hosts5968) (sound hosts5972)) (join (sound hosts5976) (sound hosts5980)))) : Span (FastHost.check) 5952 5984) i lo hi
end TuranK4Minus.ClassChecks7.B186
