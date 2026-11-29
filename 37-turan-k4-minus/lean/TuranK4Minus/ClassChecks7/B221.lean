import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B221
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7072 : run (FastHost.check) 7072 4 = true := by decide +kernel
private theorem hosts7076 : run (FastHost.check) 7076 4 = true := by decide +kernel
private theorem hosts7080 : run (FastHost.check) 7080 4 = true := by decide +kernel
private theorem hosts7084 : run (FastHost.check) 7084 4 = true := by decide +kernel
private theorem hosts7088 : run (FastHost.check) 7088 4 = true := by decide +kernel
private theorem hosts7092 : run (FastHost.check) 7092 4 = true := by decide +kernel
private theorem hosts7096 : run (FastHost.check) 7096 4 = true := by decide +kernel
private theorem hosts7100 : run (FastHost.check) 7100 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7072 7104 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7072) (sound hosts7076)) (join (sound hosts7080) (sound hosts7084))) (join (join (sound hosts7088) (sound hosts7092)) (join (sound hosts7096) (sound hosts7100)))) : Span (FastHost.check) 7072 7104) i lo hi
end TuranK4Minus.ClassChecks7.B221
