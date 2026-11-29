import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B127
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4064 : run (FastHost.check) 4064 4 = true := by decide +kernel
private theorem hosts4068 : run (FastHost.check) 4068 4 = true := by decide +kernel
private theorem hosts4072 : run (FastHost.check) 4072 4 = true := by decide +kernel
private theorem hosts4076 : run (FastHost.check) 4076 4 = true := by decide +kernel
private theorem hosts4080 : run (FastHost.check) 4080 4 = true := by decide +kernel
private theorem hosts4084 : run (FastHost.check) 4084 4 = true := by decide +kernel
private theorem hosts4088 : run (FastHost.check) 4088 4 = true := by decide +kernel
private theorem hosts4092 : run (FastHost.check) 4092 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4064 4096 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4064) (sound hosts4068)) (join (sound hosts4072) (sound hosts4076))) (join (join (sound hosts4080) (sound hosts4084)) (join (sound hosts4088) (sound hosts4092)))) : Span (FastHost.check) 4064 4096) i lo hi
end TuranK4Minus.ClassChecks7.B127
