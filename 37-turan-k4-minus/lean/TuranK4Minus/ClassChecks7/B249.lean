import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B249
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7968 : run (FastHost.check) 7968 4 = true := by decide +kernel
private theorem hosts7972 : run (FastHost.check) 7972 4 = true := by decide +kernel
private theorem hosts7976 : run (FastHost.check) 7976 4 = true := by decide +kernel
private theorem hosts7980 : run (FastHost.check) 7980 4 = true := by decide +kernel
private theorem hosts7984 : run (FastHost.check) 7984 4 = true := by decide +kernel
private theorem hosts7988 : run (FastHost.check) 7988 4 = true := by decide +kernel
private theorem hosts7992 : run (FastHost.check) 7992 4 = true := by decide +kernel
private theorem hosts7996 : run (FastHost.check) 7996 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7968 8000 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7968) (sound hosts7972)) (join (sound hosts7976) (sound hosts7980))) (join (join (sound hosts7984) (sound hosts7988)) (join (sound hosts7992) (sound hosts7996)))) : Span (FastHost.check) 7968 8000) i lo hi
end TuranK4Minus.ClassChecks7.B249
