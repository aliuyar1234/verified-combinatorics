import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B185
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5920 : run (FastHost.check) 5920 4 = true := by decide +kernel
private theorem hosts5924 : run (FastHost.check) 5924 4 = true := by decide +kernel
private theorem hosts5928 : run (FastHost.check) 5928 4 = true := by decide +kernel
private theorem hosts5932 : run (FastHost.check) 5932 4 = true := by decide +kernel
private theorem hosts5936 : run (FastHost.check) 5936 4 = true := by decide +kernel
private theorem hosts5940 : run (FastHost.check) 5940 4 = true := by decide +kernel
private theorem hosts5944 : run (FastHost.check) 5944 4 = true := by decide +kernel
private theorem hosts5948 : run (FastHost.check) 5948 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5920 5952 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5920) (sound hosts5924)) (join (sound hosts5928) (sound hosts5932))) (join (join (sound hosts5936) (sound hosts5940)) (join (sound hosts5944) (sound hosts5948)))) : Span (FastHost.check) 5920 5952) i lo hi
end TuranK4Minus.ClassChecks7.B185
