import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B252
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8064 : run (FastHost.check) 8064 4 = true := by decide +kernel
private theorem hosts8068 : run (FastHost.check) 8068 4 = true := by decide +kernel
private theorem hosts8072 : run (FastHost.check) 8072 4 = true := by decide +kernel
private theorem hosts8076 : run (FastHost.check) 8076 4 = true := by decide +kernel
private theorem hosts8080 : run (FastHost.check) 8080 4 = true := by decide +kernel
private theorem hosts8084 : run (FastHost.check) 8084 4 = true := by decide +kernel
private theorem hosts8088 : run (FastHost.check) 8088 4 = true := by decide +kernel
private theorem hosts8092 : run (FastHost.check) 8092 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 8064 8096 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts8064) (sound hosts8068)) (join (sound hosts8072) (sound hosts8076))) (join (join (sound hosts8080) (sound hosts8084)) (join (sound hosts8088) (sound hosts8092)))) : Span (FastHost.check) 8064 8096) i lo hi
end TuranK4Minus.ClassChecks7.B252
