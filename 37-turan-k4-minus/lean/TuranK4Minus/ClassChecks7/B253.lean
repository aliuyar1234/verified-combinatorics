import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B253
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8096 : run (FastHost.check) 8096 4 = true := by decide +kernel
private theorem hosts8100 : run (FastHost.check) 8100 4 = true := by decide +kernel
private theorem hosts8104 : run (FastHost.check) 8104 4 = true := by decide +kernel
private theorem hosts8108 : run (FastHost.check) 8108 4 = true := by decide +kernel
private theorem hosts8112 : run (FastHost.check) 8112 4 = true := by decide +kernel
private theorem hosts8116 : run (FastHost.check) 8116 4 = true := by decide +kernel
private theorem hosts8120 : run (FastHost.check) 8120 4 = true := by decide +kernel
private theorem hosts8124 : run (FastHost.check) 8124 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 8096 8128 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts8096) (sound hosts8100)) (join (sound hosts8104) (sound hosts8108))) (join (join (sound hosts8112) (sound hosts8116)) (join (sound hosts8120) (sound hosts8124)))) : Span (FastHost.check) 8096 8128) i lo hi
end TuranK4Minus.ClassChecks7.B253
